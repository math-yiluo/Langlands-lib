import Langlands.Ngo.OrdinaryKostant
import Langlands.Ngo.Endoscopy.FormProof
import Langlands.Ngo.Counting.LieIntegralTestProof

/-! # Integral Kostant sections and positive stable counts -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisCocycle
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit Counting Endoscopy.StableOrbit
universe u i y v w

private theorem stableCard_re_pos {C : Type v} [Category.{w} C]
    (h : GroupoidCardinality.IsFinite C) (x : C) : 0 < (stableCard h).re := by
  classical
  let := h.classes
  let := Fintype.ofFinite (Skeleton C)
  unfold stableCard GroupoidCardinality.weightedCard
  rw [Complex.re_sum]
  apply Finset.sum_pos _ ⟨toSkeleton x, Finset.mem_univ _⟩
  intro s _
  let z := (fromSkeleton C).obj s
  let := h.automorphisms z
  let : Nonempty (z ⟶ z) := ⟨𝟙 z⟩
  have hc : 0 < Nat.card (z ⟶ z) := Nat.card_pos
  change 0 < (1 / (Nat.card (z ⟶ z) : ℂ)).re
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  positivity

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {J : CommGroupScheme (Spec (.of F))}
  (d : ReductiveLieOrbit J)

omit [IsNonarchimedeanLocalField F] in
private theorem integral_of_modelPoint
    (x : Over.mk (𝟙 (Spec (.of ↥𝒪[F]))) ⟶ d.integralLie.X)
    (hx : d.modelPoint.left = Spec.algebraMap ↥𝒪[F] F ≫ x.left) :
    d.point ∈ d.model.integralLiePoints d.integralLie d.lie := by
  let b := Spec.algebraMap ↥𝒪[F] F
  let p : (Over.map b).obj (Over.mk (𝟙 _)) ⟶ Over.mk (𝟙 _) := Over.homMk b (by simp)
  let e := (Over.mapPullbackAdj b).homEquiv (Over.mk (𝟙 _)) d.integralLie.X
  let i := d.model.lieGenericIso d.integralLie d.lie
  refine ⟨x, ?_⟩
  change e (p ≫ x) ≫ i.hom = d.point
  apply (cancel_mono i.inv).mp
  rw [Category.assoc, i.hom_inv_id, Category.comp_id]
  apply e.symm.injective
  rw [Equiv.symm_apply_apply]
  apply Over.OverMorphism.ext
  change b ≫ x.left = d.modelPoint.left
  exact hx.symm

private theorem integralKostant_of_section (hG : IsReductive d.model.group)
    (x : Over.mk (𝟙 (Spec (.of ↥𝒪[F]))) ⟶ d.integralLie.X)
    (hx : d.modelPoint.left = Spec.algebraMap ↥𝒪[F] F ≫ x.left) : IntegralKostantOrbit d := by
  have hint := integral_of_modelPoint d x hx
  refine ⟨hG, hint, ?_⟩
  intro M L _ _ _ _ ρ hρ A
  let := actionOnSections L d.lie.adjointAction
  let m : LieCosets d L := ⟨QuotientGroup.mk (1 : d.G.affinePoints (CommAlgCat.of F L)),
    1, rfl, by
      rw [inv_one, one_smul]
      exact ((lieIntegralTest_spec F L d.model d.integralLie d.lie).2.2 d.point).mpr hint⟩
  have hfix : A.frob m = m := by
    apply Subtype.ext
    exact (A.laws.1 m 1 rfl).trans (by rw [map_one])
  refine ⟨⟨m, rfl, hfix⟩, fun h => stableCard_re_pos h ?_⟩
  let := A.action
  exact { obj := SingleObj.star _, val := ⟨m, 1, by rw [one_smul, hfix]⟩ }
end

private theorem comp_left_factor {S T : Scheme.{u}} {b : T ⟶ S} {X Y : Over S}
    {c : Over.mk b ⟶ X} {x : Over.mk (𝟙 S) ⟶ X} (h : c.left = b ≫ x.left)
    (f : X ⟶ Y) : (c ≫ f).left = b ≫ (x ≫ f).left := by
  simp only [Over.comp_left, h, Category.assoc]

attribute [local instance] PinnedOrbit.affine OrdinaryPair.baseField OrdinaryPair.finite OrdinaryPair.field
  OrdinaryPair.valuation OrdinaryPair.topology OrdinaryPair.localField OrdinaryPair.algebra

theorem ordinaryKostant : OrdinaryKostantStatement.{u,i,y} := by
  intro P
  constructor
  · apply integralKostant_of_section P.s
      ((P.left.B.isReductive (P.left.p.isConnectedReductive.isReductive.baseChange _)).of_iso
        P.left.model.symm)
      (P.section₀ ≫ P.ν ≫ P.ambient.pair.pair.sectionMap ≫ P.left.differential.hom)
    exact (congrArg Over.Hom.left P.ambient.point).trans
      ((congrArg Over.Hom.left (Category.assoc P.c P.ν _)).trans
        (comp_left_factor P.generic _))
  · apply integralKostant_of_section P.t
      ((P.right.B.isReductive (P.right.p.isConnectedReductive.isReductive.baseChange _)).of_iso
        P.right.model.symm)
      (P.section₀ ≫ P.endoscopic.pair.pair.sectionMap ≫ P.right.differential.hom)
    exact (congrArg Over.Hom.left P.endoscopic.point).trans (comp_left_factor P.generic _)

end Langlands.Ngo
