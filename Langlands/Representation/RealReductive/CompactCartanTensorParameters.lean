import Langlands.Representation.RealReductive.CompactCartanCasimirEigenspace
import Langlands.Representation.RealReductive.FiniteDimensionalCartanTrace

/-! # The finite-dimensional shifts of a compact Cartan parameter -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup.FiniteDimensionalCartanTraceData

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {F : HilbertRepresentation.{v, w} G}
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {mu : 𝔱 →ₗ[ℝ] ℂ}
  (D : R.FiniteDimensionalCartanTraceData 𝔱 F Δ (-mu))

/-- The parameter of a product of the discrete-series term and a finite-dimensional weight. -/
def tensorParameter (lam : 𝔱 →ₗ[ℝ] ℂ) (i : Fin (Module.finrank ℂ F.Space)) : 𝔱 →ₗ[ℝ] ℂ :=
  lam + mu + D.weight i

theorem tensorParameter_lowest (lam : 𝔱 →ₗ[ℝ] ℂ) : D.tensorParameter lam D.lowest = lam := by
  rw [tensorParameter, D.weight_lowest, add_assoc, add_neg_cancel, add_zero]

/-- The central character of the unshifted dominant parameter occurs only at
the lowest weight of the finite-dimensional trace expansion. -/
theorem eq_lowest_of_tensorCentralCharacter_eq (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) {lam : 𝔱 →ₗ[ℝ] ℂ}
    (hlam : ∀ X, (lam X).re = 0) (hdom : R.IsDominant 𝔱 Δ lam)
    {i : Fin (Module.finrank ℂ F.Space)}
    (heq : R.compactCartanCentralCharacter h𝔱 hΔ (D.tensorParameter lam i) =
      R.compactCartanCentralCharacter h𝔱 hΔ lam) : i = D.lowest := by
  obtain ⟨roots, hroots, hw⟩ := D.rootShift i
  have hν : D.tensorParameter lam i = lam + roots.sum := by
    rw [tensorParameter, hw]
    abel
  rw [hν] at heq
  have hnil := R.eq_nil_of_traceCasimir_eq_of_add_sum_positive h𝔱 hΔ hlam hdom hroots
    (DFunLike.congr_fun heq R.traceCasimir)
  exact D.eq_lowest_of_weight_eq i (by rwa [hnil, List.sum_nil, add_zero] at hw)

end Langlands.RealReductive.RealReductiveGroup.FiniteDimensionalCartanTraceData
