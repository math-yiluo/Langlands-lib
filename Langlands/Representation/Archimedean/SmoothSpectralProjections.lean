import Langlands.Representation.Archimedean.SmoothDerivativeTopology
import Langlands.Representation.Archimedean.GKHilbertIrreducibility
import Langlands.TraceFormula.IsotypicTrace.OccurrenceCoefficients

/-! # Spectral projections in the derivative topology on smooth vectors -/

noncomputable section

open scoped Manifold ContDiff Topology
open Filter

set_option autoImplicit false

namespace Langlands.Archimedean.DerivativeSmoothVectors

variable {A M G E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [TopologicalSpace M] (I : ModelWithCorners ℝ A M)
  [Group G] [TopologicalSpace G] [ChartedSpace M G] [LieGroup I ∞ G]
  [NormedAddCommGroup E] [NormedSpace ℂ E] (R : G →* (E →L[ℂ] E))

variable (T : E →L[ℂ] E) (commutes : ∀ g x, T (R g x) = R g (T x))

include commutes

omit [LieGroup I ∞ G] in
private theorem isSmoothVector_comp_of_commutes {x : E} (hx : IsSmoothVector I R x) :
    IsSmoothVector I R (T x) := by
  have he : orbitMap R (T x) = (T.restrictScalars ℝ) ∘ orbitMap R x :=
    funext fun g => (commutes g x).symm
  change ContMDiff I 𝓘(ℝ, E) ∞ (orbitMap R (T x))
  rw [he]
  exact (T.restrictScalars ℝ).contDiff.contMDiff.comp hx

omit [LieGroup I ∞ G] in
private theorem lieDerivative_comp_of_commutes {x : E} (hx : IsSmoothVector I R x)
    (X : A) : lieDerivative I R X (T x) = T (lieDerivative I R X x) := by
  let S := T.restrictScalars ℝ
  have he : orbitMap R (T x) = S ∘ orbitMap R x := funext fun g => (commutes g x).symm
  have hx' : MDifferentiableAt I 𝓘(ℝ, E) (orbitMap R x) 1 :=
    hx.mdifferentiableAt (by simp)
  have hS : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) S (R 1 x) :=
    S.differentiableAt.mdifferentiableAt
  rw [lieDerivative, he, mfderiv_comp 1 hS hx', ContinuousLinearMap.mfderiv_eq]
  rfl

private theorem iteratedLieDerivative_comp_of_commutes {x : E} (hx : IsSmoothVector I R x)
    (Xs : List A) : iteratedLieDerivative I R Xs (T x) = T (iteratedLieDerivative I R Xs x) := by
  induction Xs with
  | nil => rfl
  | cons X Xs ih =>
    have hword : IsSmoothVector I R (iteratedLieDerivative I R Xs x) := by
      rw [← smoothIteratedLieDerivative_apply I R Xs (⟨x, hx⟩ : smoothVectors I R)]
      exact (smoothIteratedLieDerivative I R Xs ⟨x, hx⟩).property
    rw [iteratedLieDerivative_cons, iteratedLieDerivative_cons, ih,
      lieDerivative_comp_of_commutes I R T commutes hword]

/-- A bounded operator commuting with the representation preserves the smooth vectors. -/
def commutingOperator : DerivativeSmoothVectors I R →ₗ[ℂ] DerivativeSmoothVectors I R :=
  let original := toSmooth I R
  let res := (T.toLinearMap.comp (smoothVectors I R).subtype).codRestrict
    (smoothVectors I R) (fun v => isSmoothVector_comp_of_commutes I R T commutes v.property)
  original.symm.toLinearMap.comp (res.comp original.toLinearMap)

/-- Genuine derivatives of the induced smooth operator are computed by applying the same
bounded operator to the original derivatives. -/
theorem derivativeCoordinates_commutingOperator (v : DerivativeSmoothVectors I R)
    (Xs : List A) :
    derivativeCoordinates I R (commutingOperator I R T commutes v) Xs =
      T (derivativeCoordinates I R v Xs) := by
  simp only [derivativeCoordinates_apply]
  change iteratedLieDerivative I R Xs (T (toSmooth I R v : E)) = _
  exact iteratedLieDerivative_comp_of_commutes I R T commutes (toSmooth I R v).property Xs

omit commutes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : G →* (H →L[ℂ] H)) {J : Type*} (W : J → Submodule ℂ H)
  [∀ j, CompleteSpace (W j)]
  (hclosed : ∀ j, IsClosed (W j : Set H)) (hstable : ∀ j g x, x ∈ W j → π g x ∈ W j)
  (hunitary : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y)

/-- In a Hilbert sum of invariant subspaces, the finite sums of orthogonal projections
converge on every smooth vector in its genuine word-derivative topology. -/
theorem hasSum_smoothOrthogonalProjection
    (hsum : IsHilbertSum ℂ (fun j => W j) (fun j => (W j).subtypeₗᵢ))
    (v : DerivativeSmoothVectors I π) :
    HasSum (fun j => commutingOperator I π (W j).starProjection
      (starProjection_commutes_of_invariant π (W j) (hclosed j) (hstable j) hunitary) v) v := by
  apply (tendsto_iff_derivativeCoordinates I π).2
  intro Xs
  simp only [← derivativeCoordinates_apply]
  simp only [map_sum, Finset.sum_apply, derivativeCoordinates_commutingOperator]
  exact Langlands.TraceFormula.IsotypicTrace.hasSum_starProjection_of_isHilbertSum W hsum
    (derivativeCoordinates I π v Xs)

end Langlands.Archimedean.DerivativeSmoothVectors
