import Langlands.Endoscopy.Weighted.FacetGeometricSplit
import Langlands.Endoscopy.Weighted.FacetSplitTorusFactor
import Langlands.Endoscopy.Weighted.FacetChartDirection
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Rational.NormalizerParabolicPoints

/-! # The split rank bound of the geometric model from the residual rank comparison -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GradedNilpotent
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- Under the one-chart hypotheses, for every grading descending a standard geometric grading,
the split rank over the residue field of the identity component of the fixed group is at most
the split rank over the local field of the chart group. -/
def GeometricResidualSplitRankStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → C.Realizes t → t.Position v →
    (∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) →
    ∀ Γ : GeometricGrading t v w, Γ.Standard → ∀ {M : Residual t v} (L : M.Grading),
      L.Descends Γ → splitRank (identityComponent L.C) ≤ splitRank C.G

namespace Chart

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "torBC" => CommGroupScheme.baseChange (algebraBaseMap F K)

section SpecialTorus

variable (C : Chart R P) {T : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom T.toGrp.X.hom] {a : T.toGrp ⟶ C.G} (ha : IsMaximalSplitTorus a)
  (hs : ∀ s : GeometricLie.Points (SeparableClosure F) T.toGrp, ∃ b, s ≫ a.hom.hom = C.point b)

/-- The pairing of the restricted chart characters with cocharacters of the special torus. -/
def restrictPairing : cocharacterLattice T →ₗ[ℤ] (D.X →ₗ[ℤ] ℤ) :=
  (LinearMap.lcomp ℤ ℤ (C.restrict ha hs)) ∘ₗ (latticePairing T).flip

theorem restrictPairing_apply (ν : cocharacterLattice T) (χ : D.X) :
    C.restrictPairing ha hs ν χ = latticePairing T (C.restrict ha hs χ) ν :=
  rfl

/-- A cocharacter of the special torus pairing trivially with every restricted chart character
is zero. -/
theorem restrictPairing_injective : Function.Injective (C.restrictPairing ha hs) := by
  rw [injective_iff_map_eq_zero]
  intro ν hν
  have hT : IsSplitTorus T.toGrp := ha.1.1
  have hTK : IsSplitTorus ((torBC).obj T).toGrp := hT.baseChange _
  set νK := cocharacterLattice.baseChange (algebraBaseMap F K) T ν with hνK
  -- the factor of the base-changed cocharacter through the chart torus is zero
  have hfac : νK ≫ C.torusFactor ha hs = 0 := by
    apply C.p.toSplitPinning.isSplitTorus.cocharacter_eq_zero
    intro ψ
    obtain ⟨χ, rfl⟩ := C.L.weight.surjective ψ
    have h1 := latticePairing_baseChange (algebraBaseMap F K) T (C.restrict ha hs χ) ν
    rw [C.baseChange_restrict ha hs] at h1
    have h2 : latticePairing T (C.restrict ha hs χ) ν = 0 := by
      rw [← C.restrictPairing_apply ha hs, hν]
      rfl
    rw [latticePairing_apply, Category.assoc]
    rw [latticePairing_apply] at h1
    rw [h1, h2]
  -- composing with the closed immersion `BC a` shows the base-changed cocharacter is zero
  have hclosed : IsClosedSubgroup ((BC).map a) := ha.1.2.baseChange _
  have : IsClosedImmersion ((BC).map a).hom.hom.left := hclosed
  have : Mono ((BC).map a).hom.hom := Over.mono_of_mono_left _
  have hK : νK = 0 := by
    apply Additive.toMul.injective
    apply Grp.hom_ext
    apply (cancel_mono ((BC).map a).hom.hom).mp
    rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, ← C.torusFactorHom_comp ha hs]
    change (CommGroupScheme.groupHom (νK ≫ C.torusFactor ha hs) ≫ C.torusIncl).hom.hom =
      (CommGroupScheme.groupHom (0 ≫ C.torusFactor ha hs) ≫ C.torusIncl).hom.hom
    rw [hfac, Limits.zero_comp]
  exact (hT.cocharacterLattice_baseChange_bijective (algebraBaseMap F K) T).injective
    (hK.trans (map_zero _).symm)

end SpecialTorus

/-- If the torus of a chart realizing a transport contains a maximal split torus of the chart
group, the split rank of the chart group is at most the rank of the invariant directions. -/
theorem splitRank_le_finrank_invariantDirections {C : Chart R P} {t : Transport R k}
    (htC : C.Realizes t)
    (hS : ∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (_ : IsAffineHom S.toGrp.X.hom)
      (s : S.toGrp ⟶ C.G), IsMaximalSplitTorus s ∧
      ∀ z : GeometricLie.Points (SeparableClosure F) S.toGrp, ∃ a, z ≫ s.hom.hom = C.point a) :
    splitRank C.G ≤ (Module.finrank ℤ t.invariantDirections : ℕ∞) := by
  obtain ⟨S, hA, s, hs, hpts⟩ := hS
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.1.1
  rw [← (maximalSplitTorusConjugacy F C.G C.redG).2 S s hs I e]
  let Φ : cocharacterLattice S →ₗ[ℤ] t.invariantDirections :=
    LinearMap.codRestrict t.invariantDirections (C.restrictPairing hs hpts) fun ν =>
      (t.mem_invariantDirections _).2 fun τ χ =>
        (C.inApartment_restrict hs hpts ν).weight_transport htC τ χ
  have hΦ : Function.Injective Φ := fun ν ν' h =>
    C.restrictPairing_injective hs hpts (congrArg Subtype.val h)
  have hrank := LinearMap.finrank_le_finrank_of_injective hΦ
  let eC : S ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of F)) I :=
    CommGroupScheme.isoOfGroupIso e
  let cS : cocharacterLattice S ≃ₗ[ℤ] (I → ℤ) :=
    ((cocharacterLattice.congr eC).trans (splitTorus.cocharacterLatticeEquiv F I)).toIntLinearEquiv
  have : Fintype I := Fintype.ofFinite I
  have hcard : Module.finrank ℤ (cocharacterLattice S) = Nat.card I := by
    rw [cS.finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
  rw [hcard] at hrank
  exact_mod_cast hrank

end Chart

/-- The split rank bound of the geometric model follows from the residual rank comparison:
the comparison bounds the split rank of the identity component of the fixed group by that of
the chart group, and a maximal split torus inside the chart torus bounds the latter by the rank
of the invariant directions. -/
theorem geometricSplitRank_of_residual
    (h : GeometricResidualSplitRankStatement.{i,x,y,r,u}) :
    GeometricSplitRankStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w t v N hp hr hCw htC htv hv hS Γ hΓ M L hL
  exact (h hp hr hCw htC htv hv Γ hΓ L hL).trans
    (Chart.splitRank_le_finrank_invariantDirections htC hS)

end Langlands.Endoscopy.Weighted.Facet
