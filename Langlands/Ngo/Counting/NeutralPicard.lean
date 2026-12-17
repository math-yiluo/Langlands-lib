import Langlands.Ngo.Counting.ComponentOpen
import Langlands.GroupScheme.IntegralModel.TorusNeutral
import Langlands.GroupScheme.IntegralModel.CharacterValuationBound

/-! # The projection of local Picard points to the neutral model quotient -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Ngo.Counting
open IntegralModel
universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {J : CommGroupScheme (Spec (CommRingCat.of F))}
  (M : IntegralModel ↥𝒪[F] F J.toGrp) (D : BoundedTorusModel J)
  [GeometricallyConnected M.group.X.hom] (hM : M.IsSmooth)

/-- The generic identity extends to the neutral model since the unramified
integral points are bounded and the source has geometrically connected fibres. -/
def toNeutralModel : M.Hom D.neutral (𝟙 J.toGrp) := by
  have : IsAffineHom J.toGrp.X.hom := D.isTorus.isMultiplicativeType.isAffineHom
  apply D.toRelativeComponentModelData.toNeutral
  apply Classical.choice
  apply unramifiedSmoothHomExtension F _ _ (𝟙 _) M D.full hM
  rw [D.points]
  intro x hx
  simpa [rationalPoints.map] using M.baseChangeUnramified_integralPoints_le_characterValuationKernel hx

variable (L : Type u) [Field L] [ValuativeRel L] [Algebra F L] [ValuativeExtension F L]

include hM in
theorem integralPoints_le_neutral :
    (M.baseChangeValued L).integralPoints ≤ (D.neutral.baseChangeValued L).integralPoints := by
  let : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation L) := by
    constructor
    intro x y
    change ValuativeRel.valuation F x ≤ ValuativeRel.valuation F y ↔
      ValuativeRel.valuation L (algebraMap F L x) ≤ ValuativeRel.valuation L (algebraMap F L y)
    simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle]
  intro a ha
  have h := (toNeutralModel M D hM).baseChangeCoefficients ↥𝒪[L] L
  rw [CategoryTheory.Functor.map_id] at h
  simpa [rationalPoints.map] using! h.map_mem_integralPoints ha

/-- The quotient map induced by the generic identity. -/
def neutralProjection : PicardPoints M L →* PicardPoints D.neutral L :=
  QuotientGroup.map _ _ (MonoidHom.id _) (integralPoints_le_neutral M D hM L)

local notation "T" => rationalPoints (baseChanged F L J.toGrp)
local notation "q" => neutralProjection M D hM L

include hM

theorem neutralProjection_class (a : T) :
    q (picardClass M L a) = picardClass D.neutral L a := rfl

theorem neutralProjection_surjective : Function.Surjective q := by
  intro x
  obtain ⟨a, rfl⟩ := picardClass_surjective D.neutral L x
  exact ⟨picardClass M L a, rfl⟩

theorem neutralProjection_eq_one (a : T) :
    q (picardClass M L a) = 1 ↔ a ∈ (D.neutral.baseChangeValued L).integralPoints :=
  picardClass_eq_one D.neutral L a

variable (σ : L ≃ₐ[F] L)
  (hσ : ∀ z : L, σ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L))

theorem neutralProjection_aut (a : PicardPoints M L) :
    q (picardAut M L σ hσ a) = picardAut D.neutral L σ hσ (q a) := by
  obtain ⟨x, rfl⟩ := picardClass_surjective M L a
  rfl

variable [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]
local notation "R" => rationalPoints J.toGrp
local instance : TopologicalSpace R := rationalPointTopology F J.X
local instance : IsTopologicalGroup R := rationalPoint_isTopologicalGroup F J.toGrp

/-- Pulling back the identity along the projection on rational points recovers
exactly the neutral integral subgroup. -/
theorem componentOpen_neutralProjection : componentOpen M L q = integralOpen D.neutral := by
  ext a
  exact picardClass_extend_eq_one D.neutral L a

variable (hfixed : ∀ z, σ z = z → z ∈ Set.range (algebraMap F L))
  (hlang : ∀ k ∈ (M.baseChangeValued L).integralPoints, ∃ d ∈ (M.baseChangeValued L).integralPoints,
    k * rationalConjugate F L J.toGrp σ d = d)
include hfixed hlang

theorem neutralProjection_index : M.integralPoints.relIndex D.neutral.integralPoints =
    Nat.card (FixedKernel q (picardAut M L σ hσ)) := by
  rw [← componentOpen_index M L σ hσ q hfixed hlang, componentOpen_neutralProjection]
  rfl

/-- The fixed kernel is finite by compactness of the neutral integral subgroup. -/
theorem neutralProjection_finite : Finite (FixedKernel q (picardAut M L σ hσ)) := by
  apply Nat.finite_of_card_ne_zero
  rw [← neutralProjection_index M D hM L σ hσ hfixed hlang]
  have := Haar.finiteIndex_subgroupOf_compact_open D.neutral.integralPoints M.integralPoints
    D.neutral.isCompact_integralPoints_localField M.isOpen_integralPoints_localField
  exact Subgroup.FiniteIndex.index_ne_zero (H := M.integralPoints.subgroupOf D.neutral.integralPoints)

end Langlands.Ngo.Counting
