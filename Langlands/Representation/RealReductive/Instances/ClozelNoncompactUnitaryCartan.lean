import Langlands.Representation.RealReductive.Instances.ClozelNoncompactUnitaryComplexification
import Langlands.Representation.RealReductive.CompactCartan

/-! # The diagonal compact Cartan subalgebra of `U(n - 1, 1)`

See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Shimura Matrix
open scoped TensorProduct Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The real algebra `Unit → M_n(ℂ)`. -/
local notation "𝕄" n:max => Unit → Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

/-! ## Entries of the Lie algebra -/

/-- The bracket of the Lie algebra is the commutator of the matrix components. -/
theorem clozelNoncompactZero_coe_lie (X Y : (clozelNoncompactZero n).lieAlgebra) :
    ((⁅X, Y⁆ : (clozelNoncompactZero n).lieAlgebra) : 𝕄 n) () =
      (X : 𝕄 n) () * (Y : 𝕄 n) () - (Y : 𝕄 n) () * (X : 𝕄 n) () :=
  rfl

/-- Conjugation by `J = signatureMatrix n (n - 1)` multiplies the `(p, q)` entry by the signs
`J_pp J_qq`. -/
theorem signatureMatrix_conj_apply (A : Matrix (Fin n) (Fin n) ℂ) (p q : Fin n) :
    (signatureMatrix n (n - 1) * A * signatureMatrix n (n - 1)) p q =
      (if p.val < n - 1 then 1 else -1) * A p q * (if q.val < n - 1 then 1 else -1) := by
  rw [signatureMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- The diagonal entries of an element of the Lie algebra are purely imaginary. -/
theorem re_apply_self_eq_zero {X : 𝕄 n} (hX : X ∈ (clozelNoncompactZero n).lieAlgebra)
    (j : Fin n) : (X () j j).re = 0 := by
  have h := congrFun (congrFun (congrFun (mem_clozelNoncompactZero_lieAlgebra.mp hX) ()) j) j
  rw [Pi.add_apply, noncompactInvolution_apply, Matrix.add_apply, signatureMatrix_conj_apply,
    Matrix.conjTranspose_apply] at h
  have h2 := congrArg Complex.re h
  split_ifs at h2 <;> simp at h2 <;> linarith

/-- Two diagonal matrices commute. -/
theorem IsDiag.commute' {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsDiag) (hB : B.IsDiag) :
    A * B = B * A := by
  rw [← hA.diagonal_diag, ← hB.diagonal_diag, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

/-- The commutator of a diagonal matrix `diagonal d` with `Y` has entries
`(d p - d q) Y p q`. -/
theorem diagonal_commutator_apply (d : Fin n → ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) (p q : Fin n) :
    (Matrix.diagonal d * Y - Y * Matrix.diagonal d) p q = (d p - d q) * Y p q := by
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-! ## The diagonal elements `diag(i t)` -/

/-- The element `diag(i t₀, …, i t_{n-1})` of `Unit → M_n(ℂ)`. -/
def clozelDiag (t : Fin n → ℝ) : 𝕄 n :=
  fun _ => Matrix.diagonal fun j => (t j : ℂ) * Complex.I

theorem clozelDiag_apply (t : Fin n → ℝ) (p q : Fin n) :
    clozelDiag t () p q = if p = q then (t p : ℂ) * Complex.I else 0 := by
  simp [clozelDiag, Matrix.diagonal_apply]

/-- `diag(i t)` lies in the Lie algebra of `U(n - 1, 1)`. -/
theorem clozelDiag_mem (t : Fin n → ℝ) :
    clozelDiag t ∈ (clozelNoncompactZero n).lieAlgebra := by
  rw [mem_clozelNoncompactZero_lieAlgebra]
  funext u p q
  cases u
  rw [Pi.add_apply, noncompactInvolution_apply, Matrix.add_apply, signatureMatrix_conj_apply,
    Matrix.conjTranspose_apply, clozelDiag_apply, clozelDiag_apply]
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte]
    apply Complex.ext <;> split_ifs <;> simp
  · simp [hpq, Ne.symm hpq]

/-! ## The Cartan subalgebra -/

variable (n)

/-- **The diagonal Cartan subalgebra** `𝔱` of the Lie algebra of `U(n - 1, 1)`: its elements
with diagonal matrix component, the matrices `diag(i t₀, …, i t_{n-1})` with `t` real. -/
def clozelCartan : LieSubalgebra ℝ (clozelNoncompactZero n).lieAlgebra where
  carrier := {X | ((X : 𝕄 n) ()).IsDiag}
  add_mem' {X Y} hX hY := Matrix.IsDiag.add hX hY
  zero_mem' := Matrix.isDiag_zero
  smul_mem' c X hX := Matrix.IsDiag.smul c hX
  lie_mem' {X Y} hX hY := by
    change ((X : 𝕄 n) () * (Y : 𝕄 n) () - (Y : 𝕄 n) () * (X : 𝕄 n) ()).IsDiag
    rw [IsDiag.commute' hX hY, sub_self]
    exact Matrix.isDiag_zero

variable {n}

theorem mem_clozelCartan {X : (clozelNoncompactZero n).lieAlgebra} :
    X ∈ clozelCartan n ↔ ((X : 𝕄 n) ()).IsDiag :=
  Iff.rfl

/-- The element `diag(i t)` of `𝔱`. -/
def clozelCartanElem (t : Fin n → ℝ) : clozelCartan n :=
  ⟨⟨clozelDiag t, clozelDiag_mem t⟩, fun p q hpq => by simp [clozelDiag_apply, hpq]⟩

@[simp] theorem coe_clozelCartanElem (t : Fin n → ℝ) :
    (((clozelCartanElem t : clozelCartan n) : (clozelNoncompactZero n).lieAlgebra) : 𝕄 n) =
      clozelDiag t :=
  rfl

/-- An element of `𝔱` is `diag(i t)` with `t_j = Im X_jj`. -/
theorem eq_clozelCartanElem (X : clozelCartan n) :
    X = clozelCartanElem fun j =>
      ((((X : (clozelNoncompactZero n).lieAlgebra) : 𝕄 n) () j j).im) := by
  apply Subtype.ext
  apply Subtype.ext
  funext u
  cases u
  ext p q
  rw [coe_clozelCartanElem, clozelDiag_apply]
  split_ifs with hpq
  · subst hpq
    apply Complex.ext
    · simp [re_apply_self_eq_zero (X : (clozelNoncompactZero n).lieAlgebra).2]
    · simp
  · exact X.2 hpq

instance : IsLieAbelian (clozelCartan n) where
  trivial X Y := by
    apply Subtype.ext
    apply Subtype.ext
    funext u
    cases u
    change (((X : (clozelNoncompactZero n).lieAlgebra) : 𝕄 n) () *
        ((Y : (clozelNoncompactZero n).lieAlgebra) : 𝕄 n) () -
        ((Y : (clozelNoncompactZero n).lieAlgebra) : 𝕄 n) () *
        ((X : (clozelNoncompactZero n).lieAlgebra) : 𝕄 n) ()) = 0
    rw [IsDiag.commute' X.2 Y.2, sub_self]

/-- `𝔱` is its own normalizer: an element normalizing `𝔱` commutes into `𝔱` with the regular
element `diag(i · 0, i · 1, …, i · (n - 1))`, which forces its off-diagonal entries to vanish. -/
theorem clozelCartan_normalizer : (clozelCartan n).normalizer = clozelCartan n := by
  refine le_antisymm (fun X hX => ?_) (LieSubalgebra.le_normalizer _)
  rw [LieSubalgebra.mem_normalizer_iff] at hX
  let H : clozelCartan n := clozelCartanElem fun j => (j.val : ℝ)
  have h := hX _ H.2
  intro p q hpq
  have hpq' := h hpq
  rw [clozelNoncompactZero_coe_lie] at hpq'
  have e : ((H : (clozelNoncompactZero n).lieAlgebra) : 𝕄 n) () =
      Matrix.diagonal fun j => ((j.val : ℝ) : ℂ) * Complex.I := rfl
  rw [e, ← neg_sub, Matrix.neg_apply, diagonal_commutator_apply, neg_eq_zero,
    mul_eq_zero] at hpq'
  refine hpq'.resolve_left ?_
  rw [← sub_mul]
  refine mul_ne_zero ?_ Complex.I_ne_zero
  rw [sub_ne_zero]
  intro h'
  apply hpq
  apply Fin.ext
  exact_mod_cast h'

/-- `𝔱` lies in `𝔨`: a diagonal element with imaginary entries is skew-Hermitian. -/
theorem clozelCartan_le_realKAlgebra :
    clozelCartan n ≤ (clozelNoncompactZero n).realKAlgebra := by
  intro X hX
  rw [RealReductiveGroup.mem_realKAlgebra]
  change star (X : 𝕄 n) = -(X : 𝕄 n)
  funext u p q
  cases u
  rw [Pi.star_apply, Matrix.star_apply, Pi.neg_apply, Matrix.neg_apply]
  by_cases hpq : p = q
  · subst hpq
    apply Complex.ext
    · simp [re_apply_self_eq_zero X.2]
    · simp
  · rw [hX hpq, hX (Ne.symm hpq), star_zero, neg_zero]

/-- **`𝔱` is a compact Cartan subalgebra** of the Lie algebra of `U(n - 1, 1)`. -/
theorem isCompactCartan_clozelCartan :
    (clozelNoncompactZero n).IsCompactCartan (clozelCartan n) :=
  ⟨⟨inferInstance, clozelCartan_normalizer⟩, clozelCartan_le_realKAlgebra⟩

/-! ## Forms on `𝔱` -/

/-- **The form `X ↦ Σ_j ν_j X_jj`** on `𝔱`. -/
def cartanForm (ν : Fin n → ℂ) : clozelCartan n →ₗ[ℝ] ℂ where
  toFun X := ∑ j, ν j * (((X : (clozelNoncompactZero n).lieAlgebra) : 𝕄 n) () j j)
  map_add' X Y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ν j * ((((X : (clozelNoncompactZero n).lieAlgebra) : 𝕄 n) () +
      ((Y : (clozelNoncompactZero n).lieAlgebra) : 𝕄 n) ()) j j) = _
    rw [Matrix.add_apply, mul_add]
  map_smul' r X := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ν j * ((r • ((X : (clozelNoncompactZero n).lieAlgebra) : 𝕄 n) ()) j j) = _
    rw [Matrix.smul_apply, Complex.real_smul, Complex.real_smul]
    ring

theorem cartanForm_apply (ν : Fin n → ℂ) (X : clozelCartan n) :
    cartanForm ν X = ∑ j, ν j * (((X : (clozelNoncompactZero n).lieAlgebra) : 𝕄 n) () j j) :=
  rfl

theorem cartanForm_clozelCartanElem (ν : Fin n → ℂ) (t : Fin n → ℝ) :
    cartanForm ν (clozelCartanElem t) = Complex.I * ∑ j, ν j * t j := by
  rw [cartanForm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [coe_clozelCartanElem, clozelDiag_apply, ↓reduceIte]
  ring

theorem cartanForm_add (ν ν' : Fin n → ℂ) :
    cartanForm (ν + ν') = cartanForm ν + cartanForm ν' := by
  ext X
  simp only [cartanForm_apply, LinearMap.add_apply, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]

theorem cartanForm_sub (ν ν' : Fin n → ℂ) :
    cartanForm (ν - ν') = cartanForm ν - cartanForm ν' := by
  ext X
  simp only [cartanForm_apply, LinearMap.sub_apply, Pi.sub_apply, sub_mul,
    Finset.sum_sub_distrib]

theorem cartanForm_smul (c : ℂ) (ν : Fin n → ℂ) :
    cartanForm (c • ν) = c • cartanForm ν := by
  ext X
  simp only [cartanForm_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

theorem cartanForm_zero : cartanForm (0 : Fin n → ℂ) = 0 := by
  ext X
  simp [cartanForm_apply]

/-- `ν_j = -i ⟨cartanForm ν, diag(i e_j)⟩`. -/
theorem cartanForm_single (ν : Fin n → ℂ) (j : Fin n) :
    cartanForm ν (clozelCartanElem (Pi.single j 1)) = Complex.I * ν j := by
  rw [cartanForm_clozelCartanElem]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

theorem cartanForm_injective : Function.Injective (cartanForm (n := n)) := by
  intro ν ν' h
  funext j
  have := congrArg (fun f => f (clozelCartanElem (Pi.single j 1))) h
  simp only [cartanForm_single] at this
  exact mul_left_cancel₀ Complex.I_ne_zero this

/-- `t ↦ diag(i t)` as a real-linear map `ℝ^n → 𝔱`. -/
def clozelCartanElemLinear : (Fin n → ℝ) →ₗ[ℝ] clozelCartan n where
  toFun := clozelCartanElem
  map_add' s t := by
    apply Subtype.ext
    apply Subtype.ext
    funext u
    cases u
    ext p q
    change clozelDiag (s + t) () p q = clozelDiag s () p q + clozelDiag t () p q
    simp only [clozelDiag_apply]
    split_ifs <;> simp [add_mul]
  map_smul' r t := by
    apply Subtype.ext
    apply Subtype.ext
    funext u
    cases u
    ext p q
    change clozelDiag (r • t) () p q = r • clozelDiag t () p q
    simp only [clozelDiag_apply]
    split_ifs <;> simp [Complex.real_smul, mul_assoc]

theorem clozelCartanElemLinear_apply (t : Fin n → ℝ) :
    clozelCartanElemLinear t = clozelCartanElem t :=
  rfl

/-- A real-linear form on `𝔱` evaluated on `diag(i t)`. -/
theorem form_clozelCartanElem (lam : clozelCartan n →ₗ[ℝ] ℂ) (t : Fin n → ℝ) :
    lam (clozelCartanElem t) = ∑ j, t j • lam (clozelCartanElem (Pi.single j 1)) := by
  rw [← clozelCartanElemLinear_apply, ← LinearMap.comp_apply, LinearMap.pi_apply_eq_sum_univ]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (fun k => if j = k then (1 : ℝ) else 0) = Pi.single j 1 := by
    funext k
    simp [Pi.single_apply, eq_comm]
  rw [e]
  rfl

/-- **Every real-linear form on `𝔱` is `cartanForm ν`**, with `ν_j = -i λ(diag(i e_j))`. -/
theorem eq_cartanForm (lam : clozelCartan n →ₗ[ℝ] ℂ) :
    lam = cartanForm fun j => -Complex.I * lam (clozelCartanElem (Pi.single j 1)) := by
  refine LinearMap.ext fun X => ?_
  obtain ⟨t, rfl⟩ : ∃ t, X = clozelCartanElem t := ⟨_, eq_clozelCartanElem X⟩
  rw [form_clozelCartanElem, cartanForm_clozelCartanElem, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.real_smul]
  ring_nf
  rw [Complex.I_sq]
  ring

end Langlands.RealReductive
