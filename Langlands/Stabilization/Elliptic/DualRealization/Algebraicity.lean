import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # Conjugations between diagonalizable complex tori come from lattice isomorphisms -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.DualRealization

set_option autoImplicit false

open Complex Multiplicative Real

/-! ### Characters of abelian groups with values in `ℂˣ` separate points -/

/-- The homomorphism `ℚ → ℂˣ`, `q ↦ exp(2πiq)`. -/
def expRat : ℚ →+ Additive ℂˣ where
  toFun q := Additive.ofMul (Units.mk0 (exp (2 * π * I * (q : ℂ))) (exp_ne_zero _))
  map_zero' := by
    apply Additive.toMul.injective
    ext
    simp
  map_add' q r := by
    apply Additive.toMul.injective
    ext
    simp [mul_add, Complex.exp_add]

theorem expRat_eq_zero_iff (q : ℚ) : expRat q = 0 ↔ q ∈ AddSubgroup.zmultiples (1 : ℚ) := by
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · intro h
    have h1 : exp (2 * π * I * (q : ℂ)) = 1 := by
      have := congrArg (fun u : Additive ℂˣ => ((Additive.toMul u : ℂˣ) : ℂ)) h
      simpa [expRat] using this
    obtain ⟨m, hm⟩ := exp_eq_one_iff.1 h1
    refine ⟨m, ?_⟩
    have hq : (q : ℂ) = m := by
      apply mul_left_cancel₀ two_pi_I_ne_zero
      rw [hm]
      ring
    simp only [zsmul_eq_mul, mul_one]
    exact_mod_cast hq.symm
  · rintro ⟨m, rfl⟩
    apply Additive.toMul.injective
    ext
    simp only [expRat, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul, Units.val_mk0,
      zsmul_eq_mul, mul_one, Rat.cast_intCast, toMul_zero, Units.val_one]
    rw [show 2 * π * I * (m : ℂ) = m * (2 * π * I) by ring]
    exact exp_int_mul_two_pi_mul_I m

/-- The injective homomorphism `ℚ/ℤ → ℂˣ` induced by `q ↦ exp(2πiq)`. -/
def circleToUnits : AddCircle (1 : ℚ) →+ Additive ℂˣ :=
  QuotientAddGroup.lift _ expRat (by
    intro q hq
    exact AddMonoidHom.mem_ker.2 ((expRat_eq_zero_iff q).2 hq))

theorem circleToUnits_injective : Function.Injective circleToUnits := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [circleToUnits, QuotientAddGroup.lift_mk] at hx
  exact (QuotientAddGroup.eq_zero_iff q).2 ((expRat_eq_zero_iff q).1 hx)

/-- A nonzero element of an abelian group is detected by a `ℂˣ`-valued character. -/
theorem exists_char_ne_one {X : Type*} [AddCommGroup X] {x : X} (hx : x ≠ 0) :
    ∃ z : Multiplicative X →* ℂˣ, z (ofAdd x) ≠ 1 := by
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hx
  refine ⟨AddMonoidHom.toMultiplicativeLeft
    (circleToUnits.comp (show X →+ AddCircle (1 : ℚ) from c)), fun h => hc ?_⟩
  apply circleToUnits_injective
  rw [map_zero]
  have h' : (circleToUnits.comp (show X →+ AddCircle (1 : ℚ) from c)) x = 0 := by
    apply Additive.toMul.injective
    simpa using h
  exact h'

theorem eq_zero_of_forall_char {X : Type*} [AddCommGroup X] {x : X}
    (h : ∀ z : Multiplicative X →* ℂˣ, z (ofAdd x) = 1) : x = 0 := by
  by_contra hx
  obtain ⟨z, hz⟩ := exists_char_ne_one hx
  exact hz (h z)

theorem eq_of_forall_char {X : Type*} [AddCommGroup X] {x y : X}
    (h : ∀ z : Multiplicative X →* ℂˣ, z (ofAdd x) = z (ofAdd y)) : x = y := by
  rw [← sub_eq_zero]
  apply eq_zero_of_forall_char
  intro z
  rw [ofAdd_sub, map_div, h z, div_self']

/-! ### Dedekind's independence of characters -/

/-- A character which is a linear combination of finitely many characters is one of them. -/
theorem exists_eq_of_eq_sum {D : Type*} [MulOneClass D] {n : ℕ} (χ : D →* ℂ)
    (ψ : Fin n → D →* ℂ) (c : Fin n → ℂ) (h : ∀ z, χ z = ∑ k, c k * ψ k z) :
    ∃ k, χ = ψ k := by
  by_contra hne
  push Not at hne
  have hli := linearIndependent_monoidHom D ℂ
  have hmem : (χ : D → ℂ) ∈
      Submodule.span ℂ ((fun f : D →* ℂ => (f : D → ℂ)) '' Set.range ψ) := by
    have hsum : (χ : D → ℂ) = ∑ k, c k • ((ψ k : D →* ℂ) : D → ℂ) := by
      funext z
      simp [h z, Finset.sum_apply]
    rw [hsum]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨ψ k, ⟨k, rfl⟩, rfl⟩)
  exact hli.notMem_span_image (s := Set.range ψ) (x := χ)
    (by rintro ⟨k, hk⟩; exact hne k hk.symm) hmem

/-! ### Conjugate diagonalizable tori -/

variable {X X' : Type*} [AddCommGroup X] [AddCommGroup X'] {n : ℕ}

/-- Evaluation of complex characters of `X` at `x`, as a `ℂ`-valued character of the dual
torus. -/
def evalAt (x : X) : (Multiplicative X →* ℂˣ) →* ℂ where
  toFun z := (z (ofAdd x) : ℂ)
  map_one' := by simp
  map_mul' z z' := by simp

@[simp]
theorem evalAt_apply (x : X) (z : Multiplicative X →* ℂˣ) : evalAt x z = (z (ofAdd x) : ℂ) :=
  rfl

/-- Diagonal entries of conjugate diagonalized tori: the `i`-th weight of the target, as a
function of the source, is a linear combination of the source weights. -/
theorem weight_eq_sum (j : (Multiplicative X →* ℂˣ) →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (j' : (Multiplicative X' →* ℂˣ) →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (p p' : Matrix.GeneralLinearGroup (Fin n) ℂ) (w : Fin n → X) (w' : Fin n → X')
    (hp : ∀ z, (p * j z * p⁻¹).val = Matrix.diagonal (fun i => (z (ofAdd (w i)) : ℂ)))
    (hp' : ∀ z, (p' * j' z * p'⁻¹).val = Matrix.diagonal (fun i => (z (ofAdd (w' i)) : ℂ)))
    (A : Matrix.GeneralLinearGroup (Fin n) ℂ) (z : Multiplicative X →* ℂˣ) (z' : Multiplicative X' →* ℂˣ)
    (hz : j' z' = A * j z * A⁻¹) (i : Fin n) :
    (z' (ofAdd (w' i)) : ℂ) = ∑ k, ((p' * A * p⁻¹).val i k * (p' * A * p⁻¹)⁻¹.val k i) *
      (z (ofAdd (w k)) : ℂ) := by
  have hconj : p' * j' z' * p'⁻¹ = (p' * A * p⁻¹) * (p * j z * p⁻¹) * (p' * A * p⁻¹)⁻¹ := by
    rw [hz]
    group
  have hmat : (p' * j' z' * p'⁻¹).val =
      (p' * A * p⁻¹).val * (p * j z * p⁻¹).val * (p' * A * p⁻¹)⁻¹.val := by
    rw [hconj]
    simp only [Units.val_mul]
  rw [hp', hp] at hmat
  have hval := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i) hmat
  simp only [Matrix.diagonal_apply_eq] at hval
  rw [hval, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal]
  ring

/-- Each target weight is a source weight after transport by a conjugation. -/
theorem exists_weight_eq (j : (Multiplicative X →* ℂˣ) →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (j' : (Multiplicative X' →* ℂˣ) →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (p p' : Matrix.GeneralLinearGroup (Fin n) ℂ) (w : Fin n → X) (w' : Fin n → X')
    (hp : ∀ z, (p * j z * p⁻¹).val = Matrix.diagonal (fun i => (z (ofAdd (w i)) : ℂ)))
    (hp' : ∀ z, (p' * j' z * p'⁻¹).val = Matrix.diagonal (fun i => (z (ofAdd (w' i)) : ℂ)))
    (A : Matrix.GeneralLinearGroup (Fin n) ℂ) (φ : (Multiplicative X →* ℂˣ) →* (Multiplicative X' →* ℂˣ))
    (hφ : ∀ z, j' (φ z) = A * j z * A⁻¹) (i : Fin n) :
    ∃ k, ∀ z, φ z (ofAdd (w' i)) = z (ofAdd (w k)) := by
  obtain ⟨k, hk⟩ := exists_eq_of_eq_sum ((evalAt (w' i)).comp φ) (fun k => evalAt (w k))
    (fun k => (p' * A * p⁻¹).val i k * (p' * A * p⁻¹)⁻¹.val k i)
    (fun z => by
      simpa using weight_eq_sum j j' p p' w w' hp hp' A z (φ z) (hφ z) i)
  refine ⟨k, fun z => Units.ext ?_⟩
  simpa using congrArg (fun f : (Multiplicative X →* ℂˣ) →* ℂ => f z) hk

/-- The weights of an injective diagonalized torus generate the lattice. -/
theorem closure_weights_eq_top (j' : (Multiplicative X' →* ℂˣ) →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hj' : Function.Injective j') (p' : Matrix.GeneralLinearGroup (Fin n) ℂ) (w' : Fin n → X')
    (hp' : ∀ z, (p' * j' z * p'⁻¹).val = Matrix.diagonal (fun i => (z (ofAdd (w' i)) : ℂ)))
    (x' : X') : x' ∈ AddSubgroup.closure (Set.range w') := by
  by_contra hx
  set W := AddSubgroup.closure (Set.range w')
  have hq : (QuotientAddGroup.mk x' : X' ⧸ W) ≠ 0 := by
    rwa [Ne, QuotientAddGroup.eq_zero_iff]
  obtain ⟨z₀, hz₀⟩ := exists_char_ne_one hq
  let z' : Multiplicative X' →* ℂˣ :=
    z₀.comp (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' W))
  have hw : ∀ i, z' (ofAdd (w' i)) = 1 := by
    intro i
    have : (QuotientAddGroup.mk (w' i) : X' ⧸ W) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨i, rfl⟩)
    simp [z', this]
  have h1 : p' * j' z' * p'⁻¹ = 1 := by
    apply Units.ext
    rw [hp']
    simp [hw]
  have h2 : j' z' = 1 := by
    calc j' z' = p'⁻¹ * (p' * j' z' * p'⁻¹) * p' := by group
      _ = 1 := by rw [h1]; group
  have h3 : z' = 1 := (injective_iff_map_eq_one j').1 hj' z' h2
  apply hz₀
  have := congrArg (fun f : Multiplicative X' →* ℂˣ => f (ofAdd x')) h3
  simpa [z'] using this

/-- An algebraic transport of dual tori: if a homomorphism `φ` of dual tori is realized by
conjugation between diagonalized tori, with the target embedding injective, then `φ` is
induced by a homomorphism of lattices. -/
theorem exists_lattice_hom (j : (Multiplicative X →* ℂˣ) →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (j' : (Multiplicative X' →* ℂˣ) →* Matrix.GeneralLinearGroup (Fin n) ℂ) (hj' : Function.Injective j')
    (p p' : Matrix.GeneralLinearGroup (Fin n) ℂ) (w : Fin n → X) (w' : Fin n → X')
    (hp : ∀ z, (p * j z * p⁻¹).val = Matrix.diagonal (fun i => (z (ofAdd (w i)) : ℂ)))
    (hp' : ∀ z, (p' * j' z * p'⁻¹).val = Matrix.diagonal (fun i => (z (ofAdd (w' i)) : ℂ)))
    (A : Matrix.GeneralLinearGroup (Fin n) ℂ) (φ : (Multiplicative X →* ℂˣ) →* (Multiplicative X' →* ℂˣ))
    (hφ : ∀ z, j' (φ z) = A * j z * A⁻¹) :
    ∃ ψ : X' →+ X, ∀ z x', φ z (ofAdd x') = z (ofAdd (ψ x')) := by
  have hex : ∀ x' : X', ∃ x : X, ∀ z, φ z (ofAdd x') = z (ofAdd x) := by
    intro x'
    have hx' := closure_weights_eq_top j' hj' p' w' hp' x'
    induction hx' using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      obtain ⟨k, hk⟩ := exists_weight_eq j j' p p' w w' hp hp' A φ hφ i
      exact ⟨w k, hk⟩
    | zero => exact ⟨0, fun z => by simp⟩
    | add y y' _ _ hy hy' =>
      obtain ⟨x, hx⟩ := hy
      obtain ⟨x₂, hx₂⟩ := hy'
      exact ⟨x + x₂, fun z => by rw [ofAdd_add, map_mul, hx, hx₂, ofAdd_add, map_mul]⟩
    | neg y _ hy =>
      obtain ⟨x, hx⟩ := hy
      exact ⟨-x, fun z => by rw [ofAdd_neg, map_inv, hx, ofAdd_neg, map_inv]⟩
  choose f hf using hex
  refine ⟨AddMonoidHom.mk' f fun a b => ?_, fun z x' => hf x' z⟩
  apply eq_of_forall_char
  intro z
  rw [← hf, ofAdd_add, map_mul, ofAdd_add, map_mul, hf, hf]

/-- If `A` conjugates the image of an injective diagonalized embedding `j` of the dual torus of
`X` onto the image of such an embedding `j'` for `X'`, then the conjugation is induced by an
isomorphism `X ≃+ X'`. -/
theorem exists_latticeEquiv_of_conj (j : (Multiplicative X →* ℂˣ) →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (j' : (Multiplicative X' →* ℂˣ) →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hj : Function.Injective j) (hj' : Function.Injective j')
    (p p' : Matrix.GeneralLinearGroup (Fin n) ℂ) (w : Fin n → X) (w' : Fin n → X')
    (hp : ∀ z, (p * j z * p⁻¹).val = Matrix.diagonal (fun i => (z (ofAdd (w i)) : ℂ)))
    (hp' : ∀ z, (p' * j' z * p'⁻¹).val = Matrix.diagonal (fun i => (z (ofAdd (w' i)) : ℂ)))
    (A : Matrix.GeneralLinearGroup (Fin n) ℂ) (hA : ∀ t, t ∈ j.range ↔ A * t * A⁻¹ ∈ j'.range) :
    ∃ ℓ : X ≃+ X', ∀ z', A * j (z'.comp (AddMonoidHom.toMultiplicative ℓ.toAddMonoidHom)) *
      A⁻¹ = j' z' := by
  have hfwd : ∀ z, ∃ z', j' z' = A * j z * A⁻¹ := fun z => (hA (j z)).1 ⟨z, rfl⟩
  have hbwd : ∀ z', ∃ z, j z = A⁻¹ * j' z' * A⁻¹⁻¹ := by
    intro z'
    obtain ⟨z, hz⟩ := (hA (A⁻¹ * j' z' * A)).2 (by
      rw [show A * (A⁻¹ * j' z' * A) * A⁻¹ = j' z' by group]
      exact ⟨z', rfl⟩)
    exact ⟨z, by rw [hz, inv_inv]⟩
  choose f hf using hfwd
  choose g hg using hbwd
  let φ : (Multiplicative X →* ℂˣ) →* (Multiplicative X' →* ℂˣ) :=
    MonoidHom.mk' f fun a b => hj' (by rw [hf, map_mul, map_mul, hf, hf]; group)
  let φ' : (Multiplicative X' →* ℂˣ) →* (Multiplicative X →* ℂˣ) :=
    MonoidHom.mk' g fun a b => hj (by rw [hg, map_mul, map_mul, hg, hg]; group)
  have hφ : ∀ z, j' (φ z) = A * j z * A⁻¹ := hf
  have hφ' : ∀ z', j (φ' z') = A⁻¹ * j' z' * A⁻¹⁻¹ := hg
  have hφφ' : ∀ z', φ (φ' z') = z' := fun z' => hj' (by
    rw [hφ, hφ']; group)
  have hφ'φ : ∀ z, φ' (φ z) = z := fun z => hj (by
    rw [hφ', hφ]; group)
  obtain ⟨ψ, hψ⟩ := exists_lattice_hom j j' hj' p p' w w' hp hp' A φ hφ
  obtain ⟨ψ', hψ'⟩ := exists_lattice_hom j' j hj p' p w' w hp' hp A⁻¹ φ' hφ'
  have h1 : ∀ x, ψ (ψ' x) = x := by
    intro x
    apply eq_of_forall_char
    intro z
    rw [← hψ, ← hψ', hφ'φ]
  have h2 : ∀ x', ψ' (ψ x') = x' := by
    intro x'
    apply eq_of_forall_char
    intro z'
    rw [← hψ', ← hψ, hφφ']
  let ℓ : X ≃+ X' :=
    { toFun := ψ', invFun := ψ, left_inv := h1, right_inv := h2,
      map_add' := map_add ψ' }
  refine ⟨ℓ, fun z' => ?_⟩
  have hz : φ (z'.comp (AddMonoidHom.toMultiplicative ℓ.toAddMonoidHom)) = z' := by
    refine MonoidHom.ext fun x' => ?_
    rw [← ofAdd_toAdd x', hψ]
    show z' (ofAdd (ψ' (ψ (toAdd x')))) = z' (ofAdd (toAdd x'))
    rw [h2]
  rw [← hφ, hz]

end Langlands.Stabilization.Elliptic.DualRealization
