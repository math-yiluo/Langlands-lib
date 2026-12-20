import Langlands.Ngo.Counting.PeriodicPicard
import Langlands.Ngo.Counting.NeutralPicard
import Langlands.Ngo.Counting.CompletedLangProof
import Langlands.Ngo.Counting.CompletedPointsProof
import Langlands.Galois.Local.SeparableUnramifiedCompletedValuationProof

/-! # Fixed kernels for geometric Frobenius on the completed unramified field -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1500000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting
open ValuativeRel IsLocalRing IntegralModel BaseChange.Unitary
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion

universe u

variable {F : Type u} [Field F] [ValuativeRel F]
  {J : CommGroupScheme (Spec (CommRingCat.of F))}
  (M : IntegralModel ↥𝒪[F] F J.toGrp)

/-- The fixed field and integral Lang conditions for a single coefficient action,
including all its positive powers in the Lang condition. -/
def PeriodicDescent (K : Type u) [Field K] [ValuativeRel K] [Algebra F K] [ValuativeExtension F K]
    (σ : K ≃ₐ[F] K) : Prop :=
  (∀ z, σ z = z → z ∈ Set.range (algebraMap F K)) ∧
  ∀ n : ℕ, 0 < n → ∀ a ∈ (M.baseChangeValued K).integralPoints,
    ∃ d ∈ (M.baseChangeValued K).integralPoints, a * (rationalConjugate F K J.toGrp σ)^[n] d = d

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [GeometricallyConnected M.group.X.hom] (hM : M.IsSmooth)
  (Fr : Gal(SeparableClosure F/F))
  (hFr : LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
    Galois.FiniteField.geometricFrobenius 𝓀[F])

local notation "L" => CompletedField F
local notation "δ" => AlgEquiv.restrictNormal Fr (inertiaFixedField F)
local notation "τ" => completedFieldAut F δ

include hM hFr in
/-- Geometric Frobenius satisfies both conditions for a smooth model with
geometrically connected fibres. -/
theorem completed_periodicDescent : PeriodicDescent M L τ := by
  have : Smooth M.group.X.hom := hM
  have : GeometricallyConnected (integralSpecialFibre F M.group).X.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd M.group.X.hom
      (Spec.map (CommRingCat.ofHom (residue 𝒪[F])))))
  have : ConnectedSpace (integralSpecialFibre F M.group).X.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton (integralSpecialFibre F M.group).X.hom
  have hlift := ((completedPoints F).2 Fr hFr).1
  obtain ⟨_, ⟨_, hf⟩, _⟩ := completedFixed F
  exact ⟨fun z hz => ((hf Fr hlift).2 z).mp hz, (completedLang F Fr hFr).2 M⟩

variable (D : BoundedTorusModel J)

include hM in
/-- The projection to the neutral model has finite fixed kernel in every positive degree. -/
theorem PeriodicDescent.neutral_finite {K : Type u} [Field K] [ValuativeRel K]
    [Algebra F K] [ValuativeExtension F K] {σ : K ≃ₐ[F] K}
    (hσ : ∀ z, σ z ∈ Set.range (algebraMap ↥𝒪[K] K) ↔ z ∈ Set.range (algebraMap ↥𝒪[K] K))
    (h : PeriodicDescent M K σ) (n : ℕ) (hn : 0 < n) :
    Finite (FixedKernel (neutralProjection M D hM K) (picardAut M K σ hσ ^ n)) := by
  have : IsAffine J.X.left := D.isTorus.isMultiplicativeType.isAffine
  have : LocallyOfFiniteType J.X.hom := D.isTorus.isMultiplicativeType.locallyOfFiniteType
  exact periodicKernel_finite M D.neutral K σ hσ n (h.2 n hn) _
    (neutralProjection_eq_one M D hM K) hn h.1

include hM hFr in
theorem completed_neutral_finite (n : ℕ) (hn : 0 < n) :
    Finite (FixedKernel (neutralProjection M D hM L)
      (picardAut M L τ (completedFieldAut_integer F δ) ^ n)) :=
  PeriodicDescent.neutral_finite M hM D (completedFieldAut_integer F δ)
    (completed_periodicDescent M hM Fr hFr) n hn

end Langlands.Ngo.Counting
