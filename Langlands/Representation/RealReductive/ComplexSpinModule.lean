import Langlands.Representation.RealReductive.ComplexCartanFrame
import Langlands.Representation.RealReductive.CliffordFamily
import Langlands.Representation.RealReductive.SpinRepresentation

/-!
# The spin module of `𝔭 = i𝔲(n)` for `GL_n(ℂ)`

With the Hermitian frame `x_a` (`pFrameFin`) and the Clifford family `γ_a` (`cliffordFamily`),
the Clifford action of the complexification `𝔭_ℂ = 𝔤𝔩_n(ℂ)` is `c(Z) = ∑_a tr(Z x_a) γ_a`; it
satisfies `c(Z) c(W) + c(W) c(Z) = -2 tr(ZW)`. The spin action of `𝔨_ℂ = 𝔤𝔩_n(ℂ)` is
`σ(Z) = -¼ ∑_{a,b} tr([Z, x_a] x_b) γ_b γ_a`; it agrees with `spinMatrix` on skew-Hermitian
matrices and is a representation of `𝔤𝔩_n(ℂ)`.
-/

noncomputable section

namespace Langlands.RealReductive.DiracGL

open Matrix Langlands.RealReductive.Dirac Langlands.RealReductive.DiracSpin

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

/-- The Clifford family indexed by the Hermitian frame. -/
abbrev gam (n : ℕ) : Fin (n * n) → Matrix (Fin (cliffordDim (n * n))) (Fin (cliffordDim (n * n))) ℂ :=
  cliffordFamily (m := n * n)

/-- The sum over the frame indexed by `Fin (n * n)` is the sum over pairs. -/
theorem sum_fin_pairs {A : Type*} [AddCommMonoid A] (f : Matrix (Fin n) (Fin n) ℂ → A) :
    ∑ a : Fin (n * n), f (pFrameFin a) = ∑ ab, f (pFrame ab) := by
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp [pFrameFin]

theorem trace_pFrameFin (a b : Fin (n * n)) :
    trace (pFrameFin a * pFrameFin b) = if a = b then 1 else 0 := by
  rw [pFrameFin, pFrameFin, trace_real_of_herm (pFrame_conjTranspose _) (pFrame_conjTranspose _),
    traceForm_pFrame]
  simp only [Equiv.apply_eq_iff_eq]
  split_ifs <;> simp

/-- The Clifford action of `𝔭_ℂ = 𝔤𝔩_n(ℂ)`. -/
def cliffC (Z : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (cliffordDim (n * n))) (Fin (cliffordDim (n * n))) ℂ :=
  ∑ a, trace (Z * pFrameFin a) • gam n a

theorem cliffC_add (Z W : Matrix (Fin n) (Fin n) ℂ) : cliffC (Z + W) = cliffC Z + cliffC W := by
  simp [cliffC, Matrix.add_mul, trace_add, add_smul, Finset.sum_add_distrib]

theorem cliffC_smul (c : ℂ) (Z : Matrix (Fin n) (Fin n) ℂ) : cliffC (c • Z) = c • cliffC Z := by
  simp [cliffC, trace_smul, smul_smul, Finset.smul_sum]

theorem cliffC_pFrameFin (a : Fin (n * n)) : cliffC (pFrameFin a) = gam n a := by
  simp only [cliffC, trace_pFrameFin, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- `∑_a tr(Z x_a) tr(W x_a) = tr(ZW)`. -/
theorem sum_trace_mul_trace (Z W : Matrix (Fin n) (Fin n) ℂ) :
    ∑ a, trace (Z * pFrameFin a) * trace (W * pFrameFin a) = trace (Z * W) := by
  have h := complex_expansion_p W
  conv_rhs => rw [← h]
  rw [Matrix.mul_sum, trace_sum, sum_fin_pairs (fun X => trace (Z * X) * trace (W * X))]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, mul_comm]

/-- **The Clifford relation of `c`.** -/
theorem cliffC_anticomm (Z W : Matrix (Fin n) (Fin n) ℂ) :
    cliffC Z * cliffC W + cliffC W * cliffC Z = (-2 * trace (Z * W)) • 1 := by
  have hγ := isCliffordFamily_cliffordFamily (m := n * n)
  simp only [cliffC, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have e : ∑ a, ∑ b, (trace (W * pFrameFin a) * trace (Z * pFrameFin b)) • (gam n b * gam n a) =
      ∑ a, ∑ b, (trace (Z * pFrameFin a) * trace (W * pFrameFin b)) • (gam n a * gam n b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_comm (trace (W * pFrameFin b))]
  rw [e, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, ← smul_add]
  simp only [gam, hγ.anticomm, smul_smul]
  have h1 : ∀ a : Fin (n * n), ∑ b, (trace (Z * pFrameFin a) * trace (W * pFrameFin b) *
      (if a = b then (-2 : ℂ) else 0)) • (1 : Matrix (Fin (cliffordDim (n * n)))
        (Fin (cliffordDim (n * n))) ℂ) =
      (trace (Z * pFrameFin a) * trace (W * pFrameFin a) * (-2)) • 1 := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hab; simp [Ne.symm hab]
    · intro h; exact absurd (Finset.mem_univ a) h
  simp only [h1, ← Finset.sum_smul, ← Finset.sum_mul, sum_trace_mul_trace]
  rw [mul_comm (trace (Z * W))]

/-! ## The spin action of `𝔨_ℂ = 𝔤𝔩_n(ℂ)` -/

/-- Every matrix is `Z₁ + i Z₂` with `Z₁`, `Z₂` skew-Hermitian. -/
theorem skew_decomp (Z : Matrix (Fin n) (Fin n) ℂ) :
    ∃ Z₁ Z₂ : Matrix (Fin n) (Fin n) ℂ, Z₁ᴴ = -Z₁ ∧ Z₂ᴴ = -Z₂ ∧ Z = Z₁ + Complex.I • Z₂ := by
  refine ⟨(2 : ℂ)⁻¹ • (Z - Zᴴ), (2 * Complex.I)⁻¹ • (Z + Zᴴ), ?_, ?_, ?_⟩
  · rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, ← smul_neg, neg_sub]
    simp
  · rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
    have : star ((2 * Complex.I)⁻¹) = -(2 * Complex.I)⁻¹ := by
      simp
    rw [this, neg_smul]
  · rw [smul_smul]
    have : Complex.I * (2 * Complex.I)⁻¹ = (2 : ℂ)⁻¹ := by field_simp
    rw [this, ← smul_add]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring

theorem lie_skew_skew {A B : Matrix (Fin n) (Fin n) ℂ} (hA : Aᴴ = -A) (hB : Bᴴ = -B) :
    (⁅A, B⁆)ᴴ = -⁅A, B⁆ := by
  rw [lie_conjTranspose, hA, hB, Ring.lie_def, Ring.lie_def]
  noncomm_ring

theorem lie_skew_herm {A X : Matrix (Fin n) (Fin n) ℂ} (hA : Aᴴ = -A) (hX : Xᴴ = X) :
    (⁅A, X⁆)ᴴ = ⁅A, X⁆ := by
  rw [lie_conjTranspose, hA, hX, Ring.lie_def, Ring.lie_def]
  noncomm_ring

theorem mem_span_kFrameFin {K : Matrix (Fin n) (Fin n) ℂ} (hK : Kᴴ = -K) :
    K ∈ Submodule.span ℝ (Set.range (kFrameFin (n := n))) := by
  rw [range_kFrameFin]
  have h := skew_expansion hK
  rw [← neg_neg K, ← h, ← Finset.sum_neg_distrib]
  exact Submodule.sum_mem _ fun ab _ =>
    Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨ab, rfl⟩))

/-- The spin action `σ(Z) = -¼ ∑_{a,b} tr([Z, x_a] x_b) γ_b γ_a` of `𝔤𝔩_n(ℂ)`. -/
def spinC (Z : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (cliffordDim (n * n))) (Fin (cliffordDim (n * n))) ℂ :=
  (-(1 / 4 : ℂ)) • ∑ a, ∑ b, trace (⁅Z, pFrameFin a⁆ * pFrameFin b) • (gam n b * gam n a)

theorem spinC_add (Z W : Matrix (Fin n) (Fin n) ℂ) : spinC (Z + W) = spinC Z + spinC W := by
  simp only [spinC, add_lie, Matrix.add_mul, trace_add, add_smul, Finset.sum_add_distrib,
    smul_add]

theorem spinC_smul (c : ℂ) (Z : Matrix (Fin n) (Fin n) ℂ) : spinC (c • Z) = c • spinC Z := by
  simp only [spinC, smul_lie, Matrix.smul_mul, trace_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum]
  rw [smul_comm]

theorem spinC_sub (Z W : Matrix (Fin n) (Fin n) ℂ) : spinC (Z - W) = spinC Z - spinC W := by
  rw [sub_eq_add_neg, spinC_add, ← neg_one_smul ℂ W, spinC_smul, neg_one_smul, ← sub_eq_add_neg]

/-- On skew-Hermitian matrices `spinC` is `spinMatrix`. -/
theorem spinC_eq_spinMatrix {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : Zᴴ = -Z) :
    spinC Z = spinMatrix traceForm pFrameFin (gam n) Z := by
  unfold spinC spinMatrix
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have ha : (pFrameFin a)ᴴ = pFrameFin a := pFrame_conjTranspose _
  have hb : (pFrameFin b)ᴴ = pFrameFin b := pFrame_conjTranspose _
  rw [trace_real_of_herm (lie_skew_herm hZ ha) hb]

/-- **`spinC` is a representation of `𝔤𝔩_n(ℂ)`.** -/
theorem spinC_lie (Z W : Matrix (Fin n) (Fin n) ℂ) :
    spinC ⁅Z, W⁆ = spinC Z * spinC W - spinC W * spinC Z := by
  have hB := isCartanFrame (n := n)
  have hγ := isCliffordFamily_cliffordFamily (m := n * n)
  obtain ⟨Z₁, Z₂, hZ₁, hZ₂, rfl⟩ := skew_decomp Z
  obtain ⟨W₁, W₂, hW₁, hW₂, rfl⟩ := skew_decomp W
  have hl : ⁅Z₁ + Complex.I • Z₂, W₁ + Complex.I • W₂⁆ =
      ⁅Z₁, W₁⁆ + Complex.I • ⁅Z₁, W₂⁆ + Complex.I • ⁅Z₂, W₁⁆ - ⁅Z₂, W₂⁆ := by
    simp only [lie_add, add_lie, lie_smul, smul_lie, smul_add, smul_smul, Complex.I_mul_I,
      neg_one_smul]
    abel
  have hσ : ∀ {A B : Matrix (Fin n) (Fin n) ℂ}, Aᴴ = -A → Bᴴ = -B →
      spinC ⁅A, B⁆ = spinC A * spinC B - spinC B * spinC A := by
    intro A B hA hB'
    rw [spinC_eq_spinMatrix (lie_skew_skew hA hB'), spinC_eq_spinMatrix hA,
      spinC_eq_spinMatrix hB']
    exact spinMatrix_lie hB hγ A (mem_span_kFrameFin hB')
  rw [hl, spinC_sub, spinC_add, spinC_add, spinC_smul, spinC_smul, hσ hZ₁ hW₁, hσ hZ₁ hW₂,
    hσ hZ₂ hW₁, hσ hZ₂ hW₂, spinC_add, spinC_add, spinC_smul, spinC_smul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_sub,
    smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
  abel

end Langlands.RealReductive.DiracGL
