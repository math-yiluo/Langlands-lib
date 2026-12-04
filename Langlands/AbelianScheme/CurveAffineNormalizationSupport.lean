import Langlands.AbelianScheme.CurveAffineBranchResidues
import Langlands.AlgebraicGeometry.FiniteExtensionQuotientSupport

/-! # Support of the affine normalization quotient at an isolated closed point -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Langlands.AlgebraicGeometry

noncomputable section

namespace Langlands.AbelianScheme

variable {X N : Scheme.{u}} (ν : N ⟶ X) [IsAffineHom ν]
  {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hxU : x ∈ U)

/-- The quotient of normalization functions on a chart isolating one point of
the nonsmooth locus is supported at the prime of that point. -/
theorem affineNormalizationQuotient_support_subset (V : X.Opens)
    (hν : ∀ W : X.Opens, W ≤ V → IsIso (ν.app W))
    (hpoint : ∀ y ∈ U, y ∉ V → y = x) :
    letI := Scheme.Hom.affineAlgebra ν (Y₀ := U)
    Module.support Γ(X, U) (finiteExtensionQuotient Γ(X, U) Γ(N, ν ⁻¹ᵁ U)) ⊆
      {hU.primeIdealOf ⟨x, hxU⟩} := by
  letI := Scheme.Hom.affineAlgebra ν (Y₀ := U)
  apply finiteExtensionQuotient_support_subset_of_conductorPowers
  intro q hq
  let y := hU.fromSpec q
  have hyU : y ∈ U := (Set.ext_iff.mp hU.range_fromSpec y).mp ⟨q, rfl⟩
  have hyV : y ∈ V := by
    by_contra hy
    apply hq
    apply hU.fromSpec.isOpenEmbedding.injective
    exact (hpoint y hyU hy).trans (hU.fromSpec_primeIdealOf ⟨x, hxU⟩).symm
  obtain ⟨a, haV, hay⟩ := hU.exists_basicOpen_le (⟨y, hyV⟩ : V) hyU
  have haq : a ∉ q.asIdeal := by
    change q ∈ PrimeSpectrum.basicOpen a
    rw [← hU.fromSpec_preimage_basicOpen]
    exact hay
  refine ⟨a, haq, ?_⟩
  let W := X.basicOpen a
  letI := hU.isLocalization_basicOpen a
  letI := (hU.preimage ν).isLocalization_basicOpen (ν.app U a)
  let e := IsAffineOpen.appBasicOpenIsoAwayMap ν hU (hU.preimage ν) a
  haveI : IsIso (ν.app W) := hν W haV
  have hs : Function.Surjective (IsLocalization.Away.map Γ(X, W)
      Γ(N, N.basicOpen (ν.app U a)) (ν.app U).hom a) := by
    intro b
    obtain ⟨c, hc⟩ := ((ConcreteCategory.bijective_of_isIso e.hom.right).surjective.comp
      (ConcreteCategory.bijective_of_isIso (ν.app W)).surjective) b
    exact ⟨e.hom.left c, (congrArg (fun f ↦ f c) e.hom.w).trans hc⟩
  exact (IsLocalization.Away.map_surjective_iff Γ(X, W) Γ(N, N.basicOpen (ν.app U a))
    (ν.app U).hom a).mp hs

end Langlands.AbelianScheme
