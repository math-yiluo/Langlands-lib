import Langlands.Endoscopy.Weighted.WallPolynomial
import Langlands.Endoscopy.Weighted.TorusCancellationProof

/-! # Polynomial expressions with a common wall denominator: proofs -/

noncomputable section
open Filter Topology

namespace Langlands.Endoscopy.Weighted.Unramified.TorusCancellation
open LogGerm

universe t

variable {F : Type t} [Field F] {I ι : Type} [Fintype I]

/-- The span of the functions `b^α q(z) W_β(b)^{-m}` with `q` of total degree at most `D`
and `m` arbitrary. -/
def wallSpan (F : Type t) [Field F] {I : Type} [Fintype I] (ι : Type) {n : ℕ}
    (β : Fin n → I → ℤ) (D : ℕ) : Submodule F (Torus F I → (ι → F) → F) :=
  Submodule.span F {f | ∃ (α : I → ℤ) (q : MvPolynomial ι F) (m : ℕ), q.totalDegree ≤ D ∧
    f = fun b z => (eval α b : F) * MvPolynomial.eval z q * ((walls β b)⁻¹) ^ m}

theorem wallSpan_mono {n : ℕ} (β : Fin n → I → ℤ) {D E : ℕ} (h : D ≤ E) :
    wallSpan F ι β D ≤ wallSpan F ι β E :=
  Submodule.span_mono fun _ ⟨α, q, m, hq, hf⟩ => ⟨α, q, m, hq.trans h, hf⟩

theorem one_mem_wallSpan {n : ℕ} (β : Fin n → I → ℤ) :
    (1 : Torus F I → (ι → F) → F) ∈ wallSpan F ι β 0 :=
  Submodule.subset_span ⟨0, 1, 0, by simp, by funext b z; simp [eval]⟩

/-- Degrees in the integration variables add under products. -/
theorem mul_mem_wallSpan {n : ℕ} (β : Fin n → I → ℤ) {D E : ℕ}
    {f g : Torus F I → (ι → F) → F} (hf : f ∈ wallSpan F ι β D) (hg : g ∈ wallSpan F ι β E) :
    f * g ∈ wallSpan F ι β (D + E) := by
  have h := Submodule.mul_mem_mul hf hg
  rw [wallSpan, wallSpan, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨α, q, m, hq, rfl⟩, _, ⟨α', q', m', hq', rfl⟩, rfl⟩
  refine ⟨α + α', q * q', m + m',
    (MvPolynomial.totalDegree_mul q q').trans (add_le_add hq hq'), ?_⟩
  funext b z
  simp only [Pi.mul_apply, torusEval_add, Units.val_mul, map_mul, pow_add]
  ring

/-- Every element of `wallAlgebra` has some integration degree. -/
theorem exists_mem_wallSpan {n : ℕ} (β : Fin n → I → ℤ) {f : Torus F I → (ι → F) → F}
    (hf : f ∈ wallAlgebra F ι β) : ∃ D, f ∈ wallSpan F ι β D := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨α, rfl⟩ | ⟨i, rfl⟩ | rfl
    · exact ⟨0, Submodule.subset_span ⟨α, 1, 0, by simp, by funext b z; simp⟩⟩
    · exact ⟨1, Submodule.subset_span ⟨0, MvPolynomial.X i, 0, (MvPolynomial.totalDegree_X i).le,
        by funext b z; simp [eval]⟩⟩
    · exact ⟨0, Submodule.subset_span ⟨0, 1, 1, by simp, by funext b z; simp [eval]⟩⟩
  | algebraMap r =>
    refine ⟨0, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (one_mem_wallSpan β)
  | add f g _ _ hf hg =>
    obtain ⟨D, hD⟩ := hf
    obtain ⟨E, hE⟩ := hg
    exact ⟨max D E, add_mem (wallSpan_mono β (le_max_left D E) hD)
      (wallSpan_mono β (le_max_right D E) hE)⟩
  | mul f g _ _ hf hg =>
    obtain ⟨D, hD⟩ := hf
    obtain ⟨E, hE⟩ := hg
    exact ⟨D + E, mul_mem_wallSpan β hD hE⟩

/-- At a fixed torus parameter every element of `wallAlgebra` is continuous in the
integration variables, also on the walls. -/
theorem continuous_of_mem_wallAlgebra [TopologicalSpace F] [IsTopologicalRing F] {n : ℕ}
    (β : Fin n → I → ℤ) {f : Torus F I → (ι → F) → F} (hf : f ∈ wallAlgebra F ι β)
    (b : Torus F I) : Continuous (f b) := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨α, rfl⟩ | ⟨i, rfl⟩ | rfl
    · exact continuous_const
    · exact continuous_apply i
    · exact continuous_const
  | algebraMap r => exact continuous_const
  | add f g _ _ hf hg => exact hf.add hg
  | mul f g _ _ hf hg => exact hf.mul hg

variable [TopologicalSpace F]

/-- With the single auxiliary coordinate `W_β⁻¹` of degree zero, membership in `wallSpan`
gives an expression in `generated`, with equality everywhere. -/
theorem generated_of_mem_wallSpan (T : Set (Torus F I)) {n : ℕ} (β : Fin n → I → ℤ) {D : ℕ}
    {f : Torus F I → (ι → F) → F} (hf : f ∈ wallSpan F ι β D) :
    generated T (fun _ : Fin 1 => 0) (fun _ b _ => (walls β b)⁻¹) D f := by
  refine ⟨f, ?_, Eventually.of_forall fun _ _ => rfl⟩
  refine Submodule.span_mono ?_ hf
  rintro _ ⟨α, q, m, hq, rfl⟩
  refine ⟨m, D, fun _ => 0, spaceMonomial α q, spaceMonomial_mem α hq, by simp, ?_⟩
  funext b z
  simp [spaceMonomial, Finset.prod_const]

/-- The reciprocal of `W_β` is a single triangular stage: `W_β · W_β⁻¹ = 1` on `T`, and
the constant `1` is the empty product. -/
theorem triangular_wallsInv (T : Set (Torus F I)) {n : ℕ} (β : Fin n → I → ℤ)
    (hβ : ∀ j, β j ≠ 0) (hT : ∀ b ∈ T, walls β b ≠ 0) :
    Triangular (ι := ι) T (fun _ : Fin 1 => 0) (fun _ b _ => (walls β b)⁻¹) := by
  intro i
  refine ⟨n, β, hβ, hT, 1, Submodule.subset_span ⟨0, 0, Fin.elim0, spaceMonomial 0 1,
    spaceMonomial_mem 0 (by simp), by simp, ?_⟩, ?_⟩
  · funext b z
    simp [spaceMonomial, eval]
  · filter_upwards [self_mem_nhdsWithin] with b hb z
    simp [hT b hb]

theorem wallPolynomial : WallPolynomialStatement.{t} := by
  intro F _ _ _ I ι Λ κ _ _ _ _ T n β hβ hT f hf
  choose D hD using fun p : Λ × κ => exists_mem_wallSpan β (hf p.1 p.2)
  refine ⟨Finset.univ.sup D, fun ω => ⟨⟨1, fun _ => 0, fun _ b _ => (walls β b)⁻¹,
    triangular_wallsInv T β hβ hT, fun k => generated_of_mem_wallSpan T β
      (wallSpan_mono β (Finset.le_sup (Finset.mem_univ (ω, k))) (hD (ω, k)))⟩,
    fun k b => continuous_of_mem_wallAlgebra β (hf ω k) b⟩⟩

end Langlands.Endoscopy.Weighted.Unramified.TorusCancellation
