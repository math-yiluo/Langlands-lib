import Langlands.Representation.RealReductive.CasimirGL
import Langlands.Representation.Archimedean.GLTensorPRVProof
import Langlands.Representation.Archimedean.BGChaseReps
import Langlands.Representation.RealReductive.DiracInequalityProof
import Langlands.Representation.RealReductive.DiracWeightInequalityStatement
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.Basic

/-!
# The Dirac inequality for `𝔤𝔩_n(ℂ)` on highest weight vectors

Let `π` be a representation of the real Lie algebra `𝔤𝔩_n(ℂ)` by skew-Hermitian operators on a
complex inner product space `V`, whose Casimir operator `Ω_𝔤 = ∑_a π(x_a)² - ∑_i π(y_i)²`
(for the form `B = Re tr`) is the scalar `c`. Let `κ` be the complexification of the restriction
of `π` to `𝔲(n)`, a representation of `𝔤𝔩_n(ℂ)` with `κ(Y) = π(Y)` for skew-Hermitian `Y`.
If a finite-dimensional `κ`-stable subspace of `V` contains a highest weight vector of weight
`η`, and `τ` sorts `η - ρ` decreasingly, then
`c + 4 ‖ρ‖² ≤ ‖(η - ρ)∘τ + ρ‖²`.
-/

noncomputable section

namespace Langlands.RealReductive.DiracGL

open Matrix Langlands.RealReductive.Dirac Langlands.RealReductive.DiracSpin
open Langlands.Archimedean.GLPRV
open scoped InnerProductSpace TensorProduct

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

/-! ## The spin representation -/

/-- The spin representation `Z ↦ σ(Z)` of `𝔤𝔩_n(ℂ)` on `ℂᴺ`, `N = 2^{n²}`. -/
def spinRep (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Fin (cliffordDim (n * n)) → ℂ) where
  toFun Z := Matrix.toLinAlgEquiv' (spinC Z)
  map_add' Z W := by rw [spinC_add, map_add]
  map_smul' c Z := by rw [spinC_smul, map_smul]; rfl
  map_lie' {Z W} := by
    rw [spinC_lie, map_sub, map_mul, map_mul, Ring.lie_def]

theorem spinRep_apply (Z : Matrix (Fin n) (Fin n) ℂ) (t : Fin (cliffordDim (n * n)) → ℂ) :
    spinRep n Z t = spinC Z *ᵥ t :=
  Matrix.toLinAlgEquiv'_apply _ _

theorem glRho_cast (p : Fin n) : ((glRho n p : ℝ) : ℂ) = ((n : ℂ) - 1) / 2 - ((p : ℕ) : ℂ) := by
  simp [glRho]

theorem glRho_rev (p : Fin n) : glRho n (Fin.rev p) = -glRho n p := by
  have hp : (p : ℕ) + 1 ≤ n := p.isLt
  simp only [glRho, Fin.val_rev]
  rw [Nat.cast_sub hp]
  push_cast
  ring

/-- The spin module contains a highest weight vector of weight `ρ`. -/
theorem exists_spin_hw : ∃ s : Fin (cliffordDim (n * n)) → ℂ,
    IsHighestWeightVector (spinRep n) (fun p => ((glRho n p : ℝ) : ℂ)) s := by
  obtain ⟨s, hs0, hs⟩ := exists_spin_lowest (n := n)
  refine ⟨s, hs0, fun p q hpq => ?_, fun p => ?_⟩
  · rw [spinRep_apply]; exact spinC_upper hs hpq
  · rw [spinRep_apply]; simp only [glRho_cast]; exact spinC_diag hs p

/-! ## The Casimir operator of a representation -/

/-- The Casimir operator `∑_{p,q} ρ(E_pq) ρ(E_qp)` of a representation `ρ` of `𝔤𝔩_n(ℂ)`. -/
def casimirEnd {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W) : Module.End ℂ W :=
  ∑ p, ∑ q, ρ (single p q 1) * ρ (single q p 1)

theorem casimirEnd_apply {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W) (w : W) :
    casimirEnd ρ w = ∑ p, ∑ q, ρ (single p q 1) (ρ (single q p 1) w) := by
  simp only [casimirEnd, LinearMap.coe_sum, Finset.sum_apply, Module.End.mul_apply]

/-- The value `∑_p μ_p² + ∑_{p<q} (μ_p - μ_q)` of the Casimir operator on a highest weight
vector of weight `μ`. -/
def casimirValue (μ : Fin n → ℂ) : ℂ :=
  ∑ p, μ p ^ 2 + ∑ p, ∑ q, if p < q then μ p - μ q else 0

theorem casimirEnd_hw {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W) {μ : Fin n → ℂ} {w : W}
    (hw : IsHighestWeightVector ρ μ w) : casimirEnd ρ w = casimirValue μ • w := by
  rw [casimirEnd_apply, casimir_hw ρ hw, casimirValue]

/-- The eigenspace of the Casimir operator for the eigenvalue `c` is stable. -/
theorem casimir_eigen_stable {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W) (c : ℂ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (w : W) (hw : w ∈ LinearMap.ker (casimirEnd ρ - c • 1)) :
    ρ Z w ∈ LinearMap.ker (casimirEnd ρ - c • 1) := by
  rw [LinearMap.mem_ker] at hw ⊢
  have hcomm := congrArg (fun T : Module.End ℂ W => T w) (casimir_commute ρ Z)
  simp only [Module.End.mul_apply] at hcomm
  have hw' : casimirEnd ρ w = c • w := by
    rw [LinearMap.sub_apply, sub_eq_zero] at hw; simpa using hw
  rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
  change (∑ p, ∑ q, ρ (single p q 1) * ρ (single q p 1)) (ρ Z w) - c • ρ Z w = 0
  rw [← hcomm]
  change ρ Z (casimirEnd ρ w) - c • ρ Z w = 0
  rw [hw', map_smul, sub_self]

/-- A highest weight vector in a stable subspace is a highest weight vector of the restricted
representation. -/
theorem isHighestWeightVector_restrict {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W) (S : Submodule ℂ W)
    (hS : ∀ Y, ∀ s ∈ S, ρ Y s ∈ S) {μ : Fin n → ℂ} {w : W} (hwS : w ∈ S)
    (hw : IsHighestWeightVector ρ μ w) :
    IsHighestWeightVector (Langlands.Archimedean.BGChase.restrictLie ρ S hS) μ ⟨w, hwS⟩ := by
  refine ⟨fun h => hw.1 (congrArg Subtype.val h), fun p q hpq => ?_, fun p => ?_⟩
  · exact Subtype.ext (hw.2.1 p q hpq)
  · exact Subtype.ext (hw.2.2 p)

/-! ## `W₁ ⊗ W₂` inside `V ⊗ ℂᴺ = (Fin N → V)` -/

section Embed

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {N : ℕ}

/-- The embedding `W₁ ⊗ W₂ → V ⊗ ℂᴺ = (Fin N → V)`, `w ⊗ t ↦ (t_i w)_i`. -/
def tensorEmb (W₁ : Submodule ℂ V) (W₂ : Submodule ℂ (Fin N → ℂ)) :
    W₁ ⊗[ℂ] W₂ →ₗ[ℂ] (Fin N → V) :=
  (TensorProduct.piScalarRight ℂ ℂ V (Fin N)).toLinearMap ∘ₗ
    TensorProduct.map W₁.subtype W₂.subtype

theorem tensorEmb_tmul (W₁ : Submodule ℂ V) (W₂ : Submodule ℂ (Fin N → ℂ)) (w : W₁) (t : W₂) :
    tensorEmb W₁ W₂ (w ⊗ₜ t) = fun i => (t : Fin N → ℂ) i • (w : V) := by
  simp [tensorEmb]

theorem tensorEmb_injective (W₁ : Submodule ℂ V) (W₂ : Submodule ℂ (Fin N → ℂ)) :
    Function.Injective (tensorEmb W₁ W₂) :=
  (TensorProduct.piScalarRight ℂ ℂ V (Fin N)).injective.comp
    (TensorProduct.map_injective_of_flat_flat _ _ W₁.injective_subtype W₂.injective_subtype)

theorem rightTensor_add (M : Matrix (Fin N) (Fin N) ℂ) (u u' : Fin N → V) :
    rightTensor M (u + u') = rightTensor M u + rightTensor M u' := by
  funext i
  simp [rightTensor, smul_add, Finset.sum_add_distrib]

theorem rightTensor_smul (M : Matrix (Fin N) (Fin N) ℂ) (c : ℂ) (u : Fin N → V) :
    rightTensor M (c • u) = c • rightTensor M u := by
  funext i
  simp [rightTensor, Finset.smul_sum, smul_comm c]

theorem leftTensor_add (T : Module.End ℂ V) (u u' : Fin N → V) :
    leftTensor T (u + u') = leftTensor T u + leftTensor T u' := by
  funext i
  simp [leftTensor]

theorem leftTensor_smul (T : Module.End ℂ V) (c : ℂ) (u : Fin N → V) :
    leftTensor T (c • u) = c • leftTensor T u := by
  funext i
  simp [leftTensor]

/-- `1 ⊗ M` acts on `W₁ ⊗ W₂` by `c` when `M` acts on `W₂` by `c`. -/
theorem rightTensor_tensorEmb (W₁ : Submodule ℂ V) (W₂ : Submodule ℂ (Fin N → ℂ))
    (M : Matrix (Fin N) (Fin N) ℂ) (c : ℂ) (hM : ∀ t ∈ W₂, M *ᵥ t = c • t)
    (y : W₁ ⊗[ℂ] W₂) : rightTensor M (tensorEmb W₁ W₂ y) = c • tensorEmb W₁ W₂ y := by
  induction y using TensorProduct.inductionOn with
  | tmul w t =>
    rw [tensorEmb_tmul]
    funext i
    have h := congrFun (hM t t.2) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    simp only [rightTensor, Pi.smul_apply, smul_smul, ← Finset.sum_smul, h]
  | add a b ha hb =>
    rw [map_add, rightTensor_add, ha, hb, smul_add]

theorem re_tensorInner_smul (r : ℝ) (w : Fin N → V) :
    (tensorInner ((r : ℂ) • w) w).re = r * ∑ i, ‖w i‖ ^ 2 := by
  simp only [tensorInner, Pi.smul_apply, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K]
  norm_cast

omit [InnerProductSpace ℂ V] in
theorem sum_norm_sq_pos {w : Fin N → V} (hw : w ≠ 0) : 0 < ∑ i, ‖w i‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (fun j _ => sq_nonneg ‖w j‖) (Finset.mem_univ i))

end Embed

/-! ## The diagonal action on `V ⊗ S` -/

section Diag

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The diagonal action `Z ↦ κ(Z) ⊗ 1 + 1 ⊗ σ(Z)` of `𝔤𝔩_n(ℂ)` on `V ⊗ S = (Fin N → V)`. -/
def diagOp (κ : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ (Fin (cliffordDim (n * n)) → V) where
  toFun Z :=
    { toFun := fun u => leftTensor (κ Z) u + rightTensor (spinC Z) u
      map_add' := fun u u' => by rw [leftTensor_add, rightTensor_add]; abel
      map_smul' := fun c u => by rw [leftTensor_smul, rightTensor_smul, smul_add]; rfl }
  map_add' Z W := by
    refine LinearMap.ext fun u => funext fun i => ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, leftTensor,
      rightTensor, map_add, spinC_add, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' c Z := by
    refine LinearMap.ext fun u => funext fun i => ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.add_apply,
      Pi.smul_apply, leftTensor, rightTensor, map_smul, spinC_smul, Matrix.smul_apply,
      smul_eq_mul, mul_smul, Finset.smul_sum, smul_add, RingHom.id_apply]

theorem diagOp_apply (κ : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    (Z : Matrix (Fin n) (Fin n) ℂ) (u : Fin (cliffordDim (n * n)) → V) :
    diagOp κ Z u = leftTensor (κ Z) u + rightTensor (spinC Z) u := rfl

/-- `W₁ ⊗ W₂ → V ⊗ S` intertwines the tensor product action with the diagonal action. -/
theorem tensorEmb_tensorLie (κ : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    (W₁ : Submodule ℂ V) (hW₁ : ∀ Z, ∀ w ∈ W₁, κ Z w ∈ W₁)
    (W₂ : Submodule ℂ (Fin (cliffordDim (n * n)) → ℂ)) (hW₂ : ∀ Z, ∀ t ∈ W₂, spinRep n Z t ∈ W₂)
    (Z : Matrix (Fin n) (Fin n) ℂ) (y : W₁ ⊗[ℂ] W₂) :
    tensorEmb W₁ W₂ (Langlands.Archimedean.BGChase.tensorLie
        (Langlands.Archimedean.BGChase.restrictLie κ W₁ hW₁)
        (Langlands.Archimedean.BGChase.restrictLie (spinRep n) W₂ hW₂) Z y) =
      diagOp κ Z (tensorEmb W₁ W₂ y) := by
  induction y using TensorProduct.inductionOn with
  | tmul w t =>
    rw [Langlands.Archimedean.BGChase.tensorLie_tmul, map_add, tensorEmb_tmul, tensorEmb_tmul,
      tensorEmb_tmul, diagOp_apply]
    funext i
    simp only [Pi.add_apply, leftTensor, rightTensor, Langlands.Archimedean.BGChase.restrictLie_apply,
      spinRep_apply, map_smul, mulVec, dotProduct, Finset.sum_smul, mul_smul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

theorem tensorEmb_casimir (κ : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    (W₁ : Submodule ℂ V) (hW₁ : ∀ Z, ∀ w ∈ W₁, κ Z w ∈ W₁)
    (W₂ : Submodule ℂ (Fin (cliffordDim (n * n)) → ℂ)) (hW₂ : ∀ Z, ∀ t ∈ W₂, spinRep n Z t ∈ W₂)
    (y : W₁ ⊗[ℂ] W₂) :
    tensorEmb W₁ W₂ (casimirEnd (Langlands.Archimedean.BGChase.tensorLie
        (Langlands.Archimedean.BGChase.restrictLie κ W₁ hW₁)
        (Langlands.Archimedean.BGChase.restrictLie (spinRep n) W₂ hW₂)) y) =
      ∑ p, ∑ q, diagOp κ (single p q 1) (diagOp κ (single q p 1) (tensorEmb W₁ W₂ y)) := by
  rw [casimirEnd_apply]
  simp only [map_sum, tensorEmb_tensorLie]

/-- The Casimir operator `Ω_𝔨Δ` of the diagonal action is `∑_{p,q} Δ(E_pq) Δ(E_qp)`. -/
theorem diagonalCasimir_eq (π : Matrix (Fin n) (Fin n) ℂ → Module.End ℂ V)
    (κ : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V) (hκ : ∀ Y, Yᴴ = -Y → κ Y = π Y)
    (u : Fin (cliffordDim (n * n)) → V) :
    diagonalCasimir traceForm π pFrameFin kFrameFin (gam n) u =
      ∑ p, ∑ q, diagOp κ (single p q 1) (diagOp κ (single q p 1) u) := by
  have hterm : ∀ (i : Fin (n * n)) (u' : Fin (cliffordDim (n * n)) → V),
      leftTensor (π (kFrameFin i)) u' + rightTensor (spinMatrix traceForm pFrameFin (gam n)
        (kFrameFin i)) u' = diagOp κ (kFrameFin i) u' := by
    intro i u'
    have hs : (kFrameFin (n := n) i)ᴴ = -kFrameFin i := kFrame_conjTranspose _
    rw [diagOp_apply, hκ _ hs, spinC_eq_spinMatrix hs]
  unfold diagonalCasimir
  simp only [hterm]
  have h := congrArg (fun T : Module.End ℂ (Fin (cliffordDim (n * n)) → V) => T u)
    (sum_kFrameFin_sq (diagOp κ))
  simp only [LinearMap.coe_sum, Finset.sum_apply, Module.End.mul_apply, LinearMap.neg_apply] at h
  rw [h, neg_neg]

end Diag

/-- The spin Casimir `σ(Ω_𝔨)` is the Casimir operator `∑_{p,q} σ(E_pq) σ(E_qp)`. -/
theorem toLin_spinCasimir :
    Matrix.toLinAlgEquiv' (spinCasimir traceForm pFrameFin kFrameFin (gam n)) =
      casimirEnd (spinRep n) := by
  have h1 : spinCasimir traceForm pFrameFin kFrameFin (gam n) =
      -∑ i, spinC (kFrameFin (n := n) i) * spinC (kFrameFin i) := by
    unfold spinCasimir
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : (kFrameFin (n := n) i)ᴴ = -kFrameFin i := kFrame_conjTranspose _
    rw [spinC_eq_spinMatrix hs]
  have h2 := sum_kFrameFin_sq (spinRep n).toLinearMap
  simp only [LieHom.coe_toLinearMap] at h2
  rw [h1, map_neg, map_sum]
  simp only [map_mul]
  change -∑ i, spinRep n (kFrameFin i) * spinRep n (kFrameFin i) = _
  rw [h2, neg_neg]
  rfl

theorem casimirValue_ofReal (μ : Fin n → ℝ) :
    casimirValue (fun p => ((μ p : ℝ) : ℂ)) =
      ((∑ p, μ p ^ 2 + 2 * ∑ p, μ p * glRho n p : ℝ) : ℂ) := by
  rw [casimirValue, sum_lt_sub]
  push_cast
  simp only [glRho_cast]

theorem sum_add_sq (a r : Fin n → ℝ) :
    ∑ p, (a p + r p) ^ 2 = ∑ p, a p ^ 2 + 2 * ∑ p, a p * r p + ∑ p, r p ^ 2 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- **Parthasarathy's Dirac inequality for `𝔤𝔩_n(ℂ)` on highest weight vectors.** Let `π` be a
representation of the real Lie algebra `𝔤𝔩_n(ℂ)` by skew-Hermitian operators on a complex inner
product space `V` with Casimir operator `Ω_𝔤 = c` (for `B = Re tr`), and let `κ` be a
representation of the complex Lie algebra `𝔤𝔩_n(ℂ)` on `V` agreeing with `π` on `𝔲(n)`. If a
finite-dimensional `κ`-stable subspace `W₁` contains a highest weight vector of weight `η`, and
`τ` sorts `η - ρ` decreasingly, then `c + 4 ‖ρ‖² ≤ ‖(η - ρ)∘τ + ρ‖²`. -/
theorem dirac_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Matrix (Fin n) (Fin n) ℂ → Module.End ℂ V) (hπ : IsSkewRepresentation π)
    (κ : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V) (hκ : ∀ Y, Yᴴ = -Y → κ Y = π Y)
    (c : ℝ) (hc : casimirOperator π pFrameFin kFrameFin = (c : ℂ) • 1)
    (W₁ : Submodule ℂ V) [FiniteDimensional ℂ W₁] (hW₁ : ∀ Z, ∀ w ∈ W₁, κ Z w ∈ W₁)
    (η : Fin n → ℝ) {v : V} (hvW : v ∈ W₁)
    (hv : IsHighestWeightVector κ (fun p => ((η p : ℝ) : ℂ)) v)
    (τ : Equiv.Perm (Fin n)) (hτ : Antitone fun p => η (τ p) - glRho n (τ p)) :
    c + 4 * ∑ p, glRho n p ^ 2 ≤ ∑ p, (η (τ p) - glRho n (τ p) + glRho n p) ^ 2 := by
  classical
  -- the spin side: the Casimir eigenspace `W₂` through the highest weight vector of weight `ρ`
  obtain ⟨s, hs⟩ := exists_spin_hw (n := n)
  set cS : ℂ := casimirValue (fun p => ((glRho n p : ℝ) : ℂ)) with hcS
  set W₂ : Submodule ℂ (Fin (cliffordDim (n * n)) → ℂ) :=
    LinearMap.ker (casimirEnd (spinRep n) - cS • 1) with hW₂def
  have hW₂ : ∀ Z, ∀ t ∈ W₂, spinRep n Z t ∈ W₂ := fun Z t ht => casimir_eigen_stable _ _ Z t ht
  have hsW : s ∈ W₂ := by
    rw [hW₂def, LinearMap.mem_ker, LinearMap.sub_apply, casimirEnd_hw _ hs, LinearMap.smul_apply,
      Module.End.one_apply, ← hcS, sub_self]
  have hv₁ := isHighestWeightVector_restrict κ W₁ hW₁ hvW hv
  have hs₂ := isHighestWeightVector_restrict (spinRep n) W₂ hW₂ hsW hs
  -- the PRV component
  obtain ⟨x, hx⟩ := Langlands.Archimedean.GLPRV.prvComponent n W₁ W₂ _ _ _ _ _ _ hv₁ hs₂ τ (by
    intro p q hpq
    have := hτ hpq
    simp only [glRho_rev, Complex.add_re, Complex.ofReal_re]
    linarith)
  set a : Fin n → ℝ := fun p => η (τ p) - glRho n (τ p) with ha
  have hν : (fun p => ((η (τ p) : ℝ) : ℂ) + ((glRho n (Fin.rev (τ p)) : ℝ) : ℂ)) =
      fun p => ((a p : ℝ) : ℂ) := by
    funext p
    rw [glRho_rev, ha]
    push_cast
    ring
  rw [hν] at hx
  have hx' : IsHighestWeightVector (Langlands.Archimedean.BGChase.tensorLie
      (Langlands.Archimedean.BGChase.restrictLie κ W₁ hW₁)
      (Langlands.Archimedean.BGChase.restrictLie (spinRep n) W₂ hW₂)) (fun p => ((a p : ℝ) : ℂ))
      x := hx
  have hCx := casimirEnd_hw _ hx'
  -- the vector `w ∈ V ⊗ S`
  set w := tensorEmb W₁ W₂ x with hwdef
  have hw0 : w ≠ 0 := fun h =>
    hx'.1 (tensorEmb_injective W₁ W₂ (h.trans (map_zero (tensorEmb W₁ W₂)).symm))
  have hD : diagonalCasimir traceForm π pFrameFin kFrameFin (gam n) w =
      casimirValue (fun p => ((a p : ℝ) : ℂ)) • w := by
    rw [diagonalCasimir_eq π κ hκ, hwdef, ← tensorEmb_casimir κ W₁ hW₁ W₂ hW₂, hCx, map_smul]
  have hL : leftTensor (casimirOperator π pFrameFin kFrameFin) w = (c : ℂ) • w := by
    rw [hc]
    funext i
    simp [leftTensor]
  have hR : rightTensor (spinCasimir traceForm pFrameFin kFrameFin (gam n)) w = cS • w := by
    apply rightTensor_tensorEmb
    intro t ht
    rw [← Matrix.toLinAlgEquiv'_apply, toLin_spinCasimir]
    have h := LinearMap.mem_ker.mp ht
    rw [LinearMap.sub_apply, sub_eq_zero] at h
    simpa using h
  have hineq := (Langlands.RealReductive.Dirac.diracInequality (Matrix (Fin n) (Fin n) ℂ) V
    (n * n) (n * n) (cliffordDim (n * n)) traceForm pFrameFin kFrameFin π (gam n) isCartanFrame hπ
    isCliffordFamily_cliffordFamily).2 w
  rw [hD, hL, hR, ← sub_smul, ← sub_smul, hcS, casimirValue_ofReal, casimirValue_ofReal] at hineq
  have hscalar : ((∑ p, a p ^ 2 + 2 * ∑ p, a p * glRho n p : ℝ) : ℂ) - (c : ℂ) -
      ((∑ p, glRho n p ^ 2 + 2 * ∑ p, glRho n p * glRho n p : ℝ) : ℂ) =
      ((∑ p, (a p + glRho n p) ^ 2 - 4 * ∑ p, glRho n p ^ 2 - c : ℝ) : ℂ) := by
    rw [sum_add_sq]
    have hsq : ∑ p, glRho n p * glRho n p = ∑ p, glRho n p ^ 2 :=
      Finset.sum_congr rfl fun p _ => (sq _).symm
    rw [hsq]
    push_cast
    ring
  rw [hscalar, re_tensorInner_smul] at hineq
  have hpos := sum_norm_sq_pos hw0
  have hr := (mul_nonneg_iff_of_pos_right hpos).mp hineq
  simp only [ha] at hr
  linarith

end Langlands.RealReductive.DiracGL
