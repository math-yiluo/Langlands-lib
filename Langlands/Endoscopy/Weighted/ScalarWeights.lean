import Langlands.Endoscopy.Weighted.ScalarHeights
import Langlands.Endoscopy.Weighted.LeviHeightProof
import Langlands.Endoscopy.Weighted.WeightedCount
import Langlands.GroupScheme.SimplyConnected.SpecialLinearTitsCocycleRestriction

/-! # Scalar extension of rational character coordinates and Arthur weights -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory
open GroupScheme.GaloisPointComparison GroupScheme.StarActionFiniteStage
open Nonstandard
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj RationalLie

universe u v w

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient K Γ}
  {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S} {C' : LocalLevi π' ρ S}

local notation "b" => baseMap F K
local notation "s" => algebraBaseMap F (SeparableClosure F)
local notation "s'" => algebraBaseMap K (SeparableClosure K)

/-- Alignment of the chosen Levi tori and their lattice coordinates.
The weights over the two separable closures are compared over the upper closure
by the two canonical tower isomorphisms. -/
structure TorusAlignment (C : LocalLevi π ρ S) (C' : LocalLevi π' ρ S)
    (E : LeviExtension C.i C'.i) where
  torus : (CommGroupScheme.baseChange b).obj C.P.torus ≅ C'.P.torus
  inclusion : (GroupScheme.baseChange b).map C.P.inclusion ≫ E.levi.hom =
    CommGroupScheme.groupHom torus.hom ≫ C'.P.inclusion
  sep : Spec (CommRingCat.of (SeparableClosure K)) ⟶ Spec (CommRingCat.of (SeparableClosure F))
  tower : sep ≫ s = s' ≫ b
  weight (x : D.X) : C'.L.weight x =
    (CommGroupScheme.baseChange s').map torus.inv ≫ (towerIso b s' C.P.torus).inv ≫
      towerCharacterOf s sep C.P.torus (s' ≫ b) tower (C.L.weight x)

namespace TorusAlignment

variable {E : LeviExtension C.i C'.i} (A : TorusAlignment C C' E)

/-- The restriction of an extended rational character is the extension
of its restriction, written in the upper torus. -/
theorem torus_character (χ : rationalCharacters C.M) :
    (characterRestrict C'.P.inclusion (E.character χ) : characterLattice C'.P.torus) =
      A.torus.inv ≫ characterLattice.baseChange b C.P.torus (characterRestrict C.P.inclusion χ) := by
  have hi : C'.P.inclusion ≫ E.levi.inv =
      CommGroupScheme.groupHom A.torus.inv ≫ (GroupScheme.baseChange b).map C.P.inclusion := by
    have h : CommGroupScheme.groupHom A.torus.inv ≫ CommGroupScheme.groupHom A.torus.hom =
        𝟙 C'.P.torus.toGrp := congrArg CommGroupScheme.groupHom A.torus.inv_hom_id
    apply (cancel_mono E.levi.hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, A.inclusion,
      ← Category.assoc, h, Category.id_comp]
  let χ' := (rationalCharacters.baseChange b χ).toMul
  change _ = A.torus.inv ≫ characterLattice.baseChange b C.P.torus
    (torusCharacterRestrict C.P.inclusion χ)
  rw [characterLattice.baseChange_torusCharacterRestrict]
  change Additive.ofMul (C'.P.inclusion ≫ E.levi.inv ≫ χ') =
    Additive.ofMul (CommGroupScheme.groupHom A.torus.inv ≫
      (GroupScheme.baseChange b).map C.P.inclusion ≫ χ')
  rw [← Category.assoc, hi, Category.assoc]

include A in
/-- The integral coordinate of every rational Levi character persists. -/
theorem restrict_character (χ : rationalCharacters C.M) :
    LeviHeight.restrict C'.P C'.L (E.character χ) = LeviHeight.restrict C.P C.L χ := by
  apply C'.L.weight.injective
  rw [LeviHeightProof.weight_restrict, A.torus_character, characterLattice.baseChange_precomp,
    A.weight, LeviHeightProof.weight_restrict, towerCharacterOf_baseChange,
    ← towerCharacter_baseChange b s', towerCharacter, Iso.inv_hom_id_assoc]

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e) (U' : LocalLieFamily C' e)

include U U' in
omit [Algebra F K] in
/-- Both spaces of real heights are identified with the same fixed flat. -/
theorem rank_eq : rationalCharacterRank C.M = rationalCharacterRank C'.M := by
  rw [ScalarParabolics.rank_height C.redM, ScalarParabolics.rank_height C'.redM]
  exact ((LeviHeight.lift C.P C.L ρ e U.height).trans
    (LeviHeight.lift C'.P C'.L ρ e U'.height).symm).finrank_eq

include A U U' in
/-- Agreement on extended characters determines the same point of the fixed flat. -/
theorem lift_eq (y : rationalCharacters C.M →+ ℝ) (y' : rationalCharacters C'.M →+ ℝ)
    (hy : ∀ χ, y' (E.character χ) = y χ) :
    LeviHeight.lift C'.P C'.L ρ e U'.height y' = LeviHeight.lift C.P C.L ρ e U.height y := by
  apply U.height.1
  apply AddMonoidHom.ext
  intro χ
  change e (LeviHeight.lift C'.P C'.L ρ e U'.height y').val
      (ratMap D.X (LeviHeight.restrict C.P C.L χ)) =
    e (LeviHeight.lift C.P C.L ρ e U.height y).val (ratMap D.X (LeviHeight.restrict C.P C.L χ))
  rw [LeviHeight.lift_apply, ← A.restrict_character, LeviHeight.lift_apply, hy]

private theorem hull_reindex {I J : Type} [Finite I] [Finite J]
    (W : Submodule ℝ V) (f : I → V) (g : J → V) (p : I ≃ J)
    (h : ∀ a, g (p a) = f a) : pairedProjectedWeight W g = pairedProjectedWeight W f := by
  have hr : Set.range (fun a => W.orthogonalProjectionOnto (g a)) =
      Set.range (fun a => W.orthogonalProjectionOnto (f a)) := by
    ext z
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨a, rfl⟩ := p.surjective j
      exact ⟨a, congrArg W.orthogonalProjectionOnto (h a).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨p a, congrArg W.orthogonalProjectionOnto (h a)⟩
  unfold pairedProjectedWeight arthurWeight
  rw [hr]

variable (hOrd : ∀ x : F, FML.ord K (algebraMap F K x) = FML.ord F x)
    (hint : ∀ x ∈ C.B.integralPoints, E.point x ∈ C'.B.integralPoints)
    (a : RegularParameter π ρ S) (a' : RegularParameter π' ρ S)
    (c : LeviClasses (U.y a)) (c' : LeviClasses (U'.y a')) (g : rationalPoints C.G)

include A hOrd hint in
/-- The Arthur weights at a point and its scalar extension are equal,
independently of the orbit labels. -/
theorem weight_eq :
    arthurWeight (U'.family.data a').μ
        ((U'.family.data a').Y c' (Quotient.mk _ (E.point g))) =
      arthurWeight (U.family.data a).μ ((U.family.data a).Y c (Quotient.mk _ g)) := by
  rw [U'.weight, U.weight]
  let hr := rank_eq U U'
  let p := E.chartEquiv C.parabolics C'.parabolics C.redG C'.redG C.redM hr
  apply hull_reindex _ _ _ p
  intro t
  apply congrArg Subtype.val
  apply A.lift_eq U U'
  intro χ
  have h := E.matches_chartEquiv C.parabolics C'.parabolics C.redG C'.redG C.redM hr t
  exact congrArg Neg.neg (h.height hOrd hint g χ)

include A hOrd hint in
/-- Equality of the weighted unit at any two representatives for which
the translated Lie vectors satisfy equivalent lattice tests. -/
theorem weightedUnit_eq
    (hm : (E.point g)⁻¹ • (show RationalLie.Space C'.G from (U'.family.data a').point c') ∈
        RationalLie.lattice C'.B ↔
      g⁻¹ • (show RationalLie.Space C.G from (U.family.data a).point c) ∈ RationalLie.lattice C.B) :
    (U'.family.data a').weightedUnit c' (Quotient.mk _ (E.point g)) =
      (U.family.data a).weightedUnit c (Quotient.mk _ g) := by
  unfold LieSumData.weightedUnit
  refine congrArg₂ (· * ·) (A.weight_eq U U' hOrd hint a a' c c' g) ?_
  let x : RationalLie.Space C.G := (U.family.data a).point c
  let x' : RationalLie.Space C'.G := (U'.family.data a').point c'
  change (RationalLie.lattice C'.B).indicator (fun _ => (1 : ℝ)) ((E.point g)⁻¹ • x') =
    (RationalLie.lattice C.B).indicator (fun _ => (1 : ℝ)) (g⁻¹ • x)
  classical
  simp only [Set.indicator_apply, hm, x, x']

end TorusAlignment
end Langlands.Endoscopy.Weighted
