import Langlands.Analysis.OperatorTraceFiniteCompression
import Langlands.Representation.Unitary.DiscretePart
import Langlands.Representation.Archimedean.GKHilbertIrreducibility
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

noncomputable section

set_option autoImplicit false

open Filter Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped InnerProductSpace Topology

namespace Langlands.RealReductive

variable {K E : Type*} [Group K] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : K →* (E →L[ℂ] E)) (hu : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ)
  (κ : Representation ℂ K E) (hκ : ∀ k x, κ k x = π k x)
  (B : Submodule ℂ E) (hB : IsIrreducibleSubrepresentation κ B) [FiniteDimensional ℂ B]
  (σ : Representation ℂ K B) (hσ : ∀ k (x : B), (σ k x : E) = π k x)

include hu hκ hB hσ in
private theorem blockProjection_action (k : K) (x : E) :
    B.orthogonalProjectionOnto (π k x) = σ k (B.orthogonalProjectionOnto x) := by
  apply Subtype.ext
  rw [hσ]
  exact Langlands.Archimedean.starProjection_commutes_of_invariant π B hB.1
    (fun g y hy => (hκ g y) ▸ hB.2.2.1 g y hy) hu k x

include hu hκ hB hσ in
private theorem scalar_blockCompression (T : E →L[ℂ] E) (hc : ∀ k x, T (π k x) = π k (T x)) :
    ∃ c : ℂ, ∀ x : B, B.orthogonalProjectionOnto (T x) = c • x := by
  let P := B.orthogonalProjectionOnto
  let A : Module.End ℂ B := (P ∘L T ∘L B.subtypeL).toLinearMap
  let : Nontrivial B := Submodule.nontrivial_iff_ne_bot.mpr hB.2.1
  obtain ⟨c, hc'⟩ := Module.End.exists_eigenvalue A
  let W := Module.End.eigenspace A c
  have hw (k : K) (x : B) (hx : x ∈ W) : σ k x ∈ W := by
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    change P (T x) = c • x at hx
    change B.orthogonalProjectionOnto (T (σ k x)) = c • σ k x
    rw [hσ, hc, blockProjection_action π hu κ hκ B hB σ hσ, ← map_smul, ← hx]
  have hsub : W.map B.subtype ≤ B := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  have hinv (k : K) (x : E) (hx : x ∈ W.map B.subtype) : κ k x ∈ W.map B.subtype := by
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨σ k y, hw k y hy, (hσ k y).trans (hκ k y).symm⟩
  have hinj := Submodule.map_injective_of_injective B.injective_subtype
  have htop : W = ⊤ := by
    rcases hB.2.2.2 _ hsub (W.map B.subtype).closed_of_finiteDimensional hinv with h | h
    · exact (hc' (hinj (h.trans (Submodule.map_bot B.subtype).symm))).elim
    · exact hinj (h.trans (Submodule.map_subtype_top B).symm)
  exact ⟨c, fun x => Module.End.mem_eigenspace_iff.mp (show x ∈ W by rw [htop]; trivial)⟩

include hu hσ in
omit [CompleteSpace E] in
theorem norm_blockTrace_le (k : K) : ‖LinearMap.trace ℂ B (σ k)‖ ≤ (Module.finrank ℂ B : ℝ) := by
  let b := stdOrthonormalBasis ℂ B
  rw [LinearMap.trace_eq_sum_inner _ b]
  refine (norm_sum_le _ _).trans ?_
  have he (x : B) : ‖σ k x‖ = ‖x‖ := by
    change ‖(σ k x : E)‖ = ‖(x : E)‖
    rw [hσ]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ, hu])
  simpa only [he, b.orthonormal.norm_eq_one, one_mul, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin, mul_one] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => norm_inner_le_norm (𝕜 := ℂ) (b i) (σ k (b i)))

private theorem blockTrace_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] (A : H →L[ℂ] H) (L : Module.End ℂ H)
    (c : ℂ) (h : ∀ x, A x = c • L x) : operatorTrace A = c * LinearMap.trace ℂ H L := by
  have he : A.toLinearMap = c • L := LinearMap.ext h
  rw [← smul_eq_mul, ← map_smul, ← he, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ H),
    operatorTrace_eq_sum_diagonal (stdOrthonormalBasis ℂ H)]
  rfl

include hu hκ hB hσ in
/-- Diagonal compressions of commuting contractions on one irreducible block,
with the trace formulas before and after translation. -/
theorem exists_blockTrace_scalars (T : ℕ → E →L[ℂ] E) (hT : ∀ n x, ‖T n x‖ ≤ ‖x‖)
    (ht : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 x)) (hc : ∀ n k x, T n (π k x) = π k (T n x)) :
    ∃ b : ℕ → ℂ, (∀ n, ‖b n‖ ≤ 1) ∧ Tendsto b atTop (𝓝 1) ∧
      (∀ n, operatorTrace (B.orthogonalProjectionOnto ∘L T n ∘L B.subtypeL) =
        b n * (Module.finrank ℂ B : ℂ)) ∧
      ∀ n k, operatorTrace (B.orthogonalProjectionOnto ∘L (π k ∘L T n) ∘L B.subtypeL) =
        b n * LinearMap.trace ℂ B (σ k) := by
  choose b hb using fun n => scalar_blockCompression π hu κ hκ B hB σ hσ (T n) (hc n)
  let : Nontrivial B := Submodule.nontrivial_iff_ne_bot.mpr hB.2.1
  let x := stdOrthonormalBasis ℂ B ⟨0, Module.finrank_pos⟩
  have hx : ‖x‖ = 1 := (stdOrthonormalBasis ℂ B).orthonormal.norm_eq_one _
  refine ⟨b, fun n => ?_, ?_, fun n => ?_, fun n k => ?_⟩
  · have h := (B.norm_orthogonalProjectionOnto_apply_le (T n x)).trans (hT n x)
    rwa [hb, norm_smul, Submodule.norm_coe, hx, mul_one] at h
  · have h : Tendsto (fun n => B.orthogonalProjectionOnto (T n x)) atTop
        (𝓝 (B.orthogonalProjectionOnto x)) :=
      B.orthogonalProjectionOnto.continuous.continuousAt.tendsto.comp (ht x)
    have he := (tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) h
    simpa only [hb, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      inner_smul_right, inner_self_eq_one_of_norm_eq_one hx, mul_one] using he
  · rw [← LinearMap.trace_id]
    exact blockTrace_eq _ _ _ (hb n)
  · apply blockTrace_eq
    intro y
    change B.orthogonalProjectionOnto (π k (T n y)) = _
    rw [blockProjection_action π hu κ hκ B hB σ hσ, hb, map_smul]

end Langlands.RealReductive
