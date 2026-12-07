import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviMajorantBound
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedExistenceInputs

/-!
# Integrability of the block Levi majorant along intertwining integrals

Given integrability of intertwining integrals of majorants
(`IntertwiningMajorantIntegrabilityFor F`), the block Levi majorant of a `K`-finite vector of a
principal series on the singleton shape, with refined parameter `s ∘ block`, has integrable
intertwining integrand for `Re s` in a translated inversion cone. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal
open MeasureTheory

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis BlockShape

variable {F : Type} [RCLike F] [MeasurableSpace F] [BorelSpace F] {N : ℕ}

/-- Under majorant integrability, for every length bound `L` there is `c` such that the block
Levi majorant `G_D` of a `K`-finite vector of a principal series on the singleton shape with
parameter `s ∘ block`, for every word `D` of length at most `L` in the directions of the compact
block Levi, has integrable intertwining integrand `x ↦ G_D(w_σ⁻¹ n(x) g)` once
`Re s_i - Re s_j > c` on the inversions of `σ`. -/
theorem exists_integrable_leviSupMajorant (hS : IntertwiningMajorantIntegrabilityFor F)
    (μ : AdditiveHaarMeasure F) (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))
    {π : Blocks F (singletons N)}
    (χ : ∀ l, Langlands.GeneralLinear ((singletons N).size l) F → ℂ) (hχ1 : ∀ l, χ l 1 = 1)
    (hχ : ∀ l, ∀ φ ∈ (π l).KFinite, ∃ c : ℂ, φ = c • χ l)
    {Cχ : ℝ} {α : Fin N → ℝ}
    (hgrowth : ∀ (a : Fin N → Fˣ) l, ‖χ l (singletonLevi F a l)‖ ≤ Cχ * ‖(a l : F)‖ ^ α l)
    (L : ℕ) :
    ∃ c : ℝ, ∀ s : Fin B.length → ℂ,
      (∀ ij ∈ permutationInversions B.length σ, c < (s ij.1).re - (s ij.2).re) →
      ∀ {f : Langlands.GeneralLinear N F → ℂ}, f ∈ inducedKFinite π (singletonParameter B s) →
      ∀ D : List (Matrix (Fin N) (Fin N) F), (∀ X ∈ D, X ∈ compactLeviDirections B) →
      D.length ≤ L → ∀ g : Langlands.GeneralLinear N F,
        Integrable (fun x : InversionCoordinates B σ → F =>
            leviSupMajorant F B D f
              ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g))
          (Measure.pi fun _ => μ.measure) := by
  obtain ⟨c₂, hc₂⟩ := exists_leviSupMajorant_le B χ hχ1 hχ hgrowth
  obtain ⟨c, hc⟩ := hS μ N B σ (((2 * L : ℕ) : ℝ) + c₂)
  refine ⟨c, fun s hs f hf D hD hDL g => ?_⟩
  obtain ⟨C, hC0, hC'⟩ := hc₂ D hD s hf
  have hC : ∀ (m : B.Levi F) (u κ : Langlands.GeneralLinear N F),
      u ∈ B.unipotentSubgroup F → κ ∈ unitaryCompact F N →
      leviSupMajorant F B D f (B.leviEmbedding F m * u * κ) ≤
        C * ((∏ i, ((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ) ^
            ((s i).re + blockHalfExponent B.size i)) *
          unitHeight (A := Matrix (Fin N) (Fin N) F) (B.leviEmbedding F m) ^
            (((2 * L : ℕ) : ℝ) + c₂)) := by
    intro m u κ hu hκ
    refine (hC' m u κ hu hκ).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (NNReal.coe_nonneg _) _)) hC0)
    refine Real.rpow_le_rpow_of_exponent_le (one_le_unitHeight _) ?_
    have : ((2 * D.length : ℕ) : ℝ) ≤ ((2 * L : ℕ) : ℝ) := by exact_mod_cast by omega
    linarith
  have hCpos : 0 < C + 1 := by linarith
  have hb : ∀ (m : B.Levi F) (u : Langlands.GeneralLinear N F), u ∈ B.unipotentSubgroup F →
      ∀ k ∈ unitaryCompact F N,
        |(C + 1)⁻¹ * leviSupMajorant F B D f (B.leviEmbedding F m * u * k)| ≤
          (∏ i, ((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ) ^
              ((s i).re + blockHalfExponent B.size i)) *
            unitHeight (A := Matrix (Fin N) (Fin N) F) (B.leviEmbedding F m) ^
              (((2 * L : ℕ) : ℝ) + c₂) := by
    intro m u hu k hk
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hCpos.le)
      (leviSupMajorant_nonneg B D hf.1.1 _))]
    have hP0 : 0 ≤ (∏ i, ((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ) ^
          ((s i).re + blockHalfExponent B.size i)) *
        unitHeight (A := Matrix (Fin N) (Fin N) F) (B.leviEmbedding F m) ^
          (((2 * L : ℕ) : ℝ) + c₂) :=
      mul_nonneg (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (NNReal.coe_nonneg _) _)
        (Real.rpow_nonneg (zero_le_one.trans (one_le_unitHeight _)) _)
    have h1 := hC m u k hu hk
    rw [inv_mul_le_iff₀ hCpos]
    nlinarith
  have hint := hc (fun i => (s i).re) hs (fun h => (C + 1)⁻¹ * leviSupMajorant F B D f h)
    (continuous_const.mul (continuous_leviSupMajorant B D hf.1.1)) hb g
  exact (hint.const_mul (C + 1)).congr
    (Filter.Eventually.of_forall fun x => mul_inv_cancel_left₀ hCpos.ne' _)

end Langlands.NormalizedIntertwining.Archimedean
