import Langlands.Analysis.FiniteDimensionalInterpolation
import Langlands.Representation.Archimedean.PrincipalSeriesGKModule
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviSliceSpan

/-! # Recovery of a finite Levi slice from compact tests -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-- A continuous Levi function along the right translates of a fixed Levi point. -/
def leviCompactSection {Q : Type*} [TopologicalSpace Q]
    (j : Q → B.Levi F) (hj : Continuous j)
    (φ : B.Levi F → ℂ) (hφ : Continuous φ) (m : B.Levi F) : C(Q, ℂ) :=
  ⟨fun q => φ (m * j q), hφ.comp (continuous_const.mul hj)⟩

/-- If every separating compact test of a continuous `K`-finite Levi slice belongs to a
submodule of Levi functions, so does the slice. The tests act on the right compact
coordinate, with the left Levi coordinate left free. -/
theorem slice_mem_of_separating_tests {Q I : Type*} [TopologicalSpace Q]
    (q₀ : Q) (j : Q → B.Levi F) (hj : Continuous j) (hj₀ : j q₀ = 1)
    (hK : ∀ q i, j q i ∈ unitaryCompact F (B.size i))
    (e : I → C(Q, ℂ) →ₗ[ℂ] ℂ)
    (hsep : ∀ ψ, (∀ a, e a ψ = 0) → ψ = 0)
    (s : Fin B.length → ℂ) {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ kFiniteVectors (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F))
      (unitaryCompact F N))
    (hc : Continuous (slice B s f 1)) (W : Submodule ℂ (B.Levi F → ℂ))
    (hW : ∀ a, (fun m => e a (leviCompactSection j hj (slice B s f 1) hc m)) ∈ W) :
    slice B s f 1 ∈ W := by
  let φ := slice B s f 1
  let S := sliceSpan B s f
  let : FiniteDimensional ℂ S := finiteDimensional_sliceSpan (B := B) s hf
  have hφ : φ ∈ S := slice_mem_sliceSpan s f (one_mem _)
  let ψ := leviCompactSection j hj φ hc
  obtain ⟨r, p, b, _, hb⟩ := Langlands.Analysis.exists_interpolation S
  let T := Submodule.span ℂ (Set.range fun i : Fin r => ψ (p i))
  let : FiniteDimensional ℂ T := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hψ (m : B.Levi F) : ψ m ∈ T := by
    have hsum : ψ m = ∑ i, b i m • ψ (p i) := by
      ext q
      have h := hb _ (mul_compact_mem_sliceSpan s f hφ (hK q)) m
      simpa only [ψ, leviCompactSection, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
        ContinuousMap.coe_mk, smul_eq_mul, mul_comm (b _ _)] using h
    rw [hsum]
    exact T.sum_mem fun i _ => T.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  let eval : C(Q, ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun u => u q₀
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  obtain ⟨d, a, c, he⟩ := exists_sum_of_separating e T (fun u _ => hsep u) eval
  have hsum : φ = ∑ i, c i • fun m => e (a i) (ψ m) := by
    funext m
    have h := he (ψ m) (hψ m)
    change φ (m * j q₀) = _ at h
    simpa only [hj₀, mul_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  change φ ∈ W
  rw [hsum]
  exact W.sum_mem fun i _ => W.smul_mem _ (hW (a i))

end Langlands.NormalizedIntertwining.Archimedean
