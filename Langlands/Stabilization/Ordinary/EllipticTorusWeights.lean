import Langlands.Stabilization.StandardModel.MatrixTorusConjugacy
import Langlands.Stabilization.Elliptic.DualRealization.MatrixTorus
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Weights of diagonalized matrix tori -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.EllipticTorus

open Multiplicative Endoscopy.Parameter StandardModel Matrix

variable {n : ℕ}

/-- The `i`-th diagonal entry of `p g p⁻¹`. -/
def weight (p g : ComplexGL n) (i : Fin n) : ℂ := (p * g * p⁻¹).val i i

/-- The invertible diagonal matrix with the given diagonal entries. -/
def diagUnit : (Fin n → ℂˣ) →* ComplexGL n :=
  (Units.map (Matrix.diagonalRingHom (Fin n) ℂ).toMonoidHom).comp
    MulEquiv.piUnits.symm.toMonoidHom

theorem diagUnit_val (d : Fin n → ℂˣ) :
    (diagUnit d).val = Matrix.diagonal (fun i => (d i : ℂ)) := rfl

/-- Commuting with an invertible diagonal matrix. -/
theorem commute_diag_iff {P Q : ComplexGL n} {d : Fin n → ℂ} (hQ : Q.val = Matrix.diagonal d) :
    P * Q = Q * P ↔ ∀ i j, P.val i j ≠ 0 → d i = d j := by
  rw [Units.ext_iff, Units.val_mul, Units.val_mul, hQ]
  constructor
  · intro h i j hij
    have := congrFun (congrFun h i) j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (d i)] at this
    exact (mul_left_cancel₀ hij this).symm
  · intro h
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : P.val i j = 0
    · rw [hij, zero_mul, mul_zero]
    · rw [h i j hij, mul_comm]

/-- Commuting with an element diagonalized by `p`. -/
theorem commute_iff_of_diag {p g t : ComplexGL n} {d : Fin n → ℂ}
    (ht : (p * t * p⁻¹).val = Matrix.diagonal d) :
    g * t = t * g ↔ ∀ i j, (p * g * p⁻¹).val i j ≠ 0 → d i = d j := by
  have hconj : g * t = t * g ↔
      (p * g * p⁻¹) * (p * t * p⁻¹) = (p * t * p⁻¹) * (p * g * p⁻¹) := by
    constructor
    · intro h
      calc (p * g * p⁻¹) * (p * t * p⁻¹) = p * (g * t) * p⁻¹ := by group
        _ = p * (t * g) * p⁻¹ := by rw [h]
        _ = (p * t * p⁻¹) * (p * g * p⁻¹) := by group
    · intro h
      calc g * t = p⁻¹ * ((p * g * p⁻¹) * (p * t * p⁻¹)) * p := by group
        _ = p⁻¹ * ((p * t * p⁻¹) * (p * g * p⁻¹)) * p := by rw [h]
        _ = t * g := by group
  rw [hconj]
  exact commute_diag_iff ht

section Torus

variable {r : ℕ} {T : Subgroup (ComplexGL n)} {p : ComplexGL n} {a : Fin n → Fin r → ℤ}

/-- The defining property of a diagonalized matrix torus. -/
def IsTorusData (T : Subgroup (ComplexGL n)) (p : ComplexGL n) (a : Fin n → Fin r → ℤ) : Prop :=
  ∀ g : ComplexGL n, g ∈ T ↔ ∃ t : Fin r → ℂˣ,
    (p * g * p⁻¹).val = Matrix.diagonal (fun i => ((∏ k, t k ^ a i k : ℂˣ) : ℂ))

theorem IsTorusData.diag (h : IsTorusData T p a) {g : ComplexGL n} (hg : g ∈ T) :
    (p * g * p⁻¹).val = Matrix.diagonal (weight p g) := by
  obtain ⟨t, ht⟩ := (h g).1 hg
  have hw : weight p g = fun i => ((∏ k, t k ^ a i k : ℂˣ) : ℂ) := by
    funext i
    rw [weight, ht, Matrix.diagonal_apply_eq]
  rw [hw, ht]

theorem IsTorusData.weight_ne_zero (h : IsTorusData T p a) {g : ComplexGL n} (hg : g ∈ T)
    (i : Fin n) : weight p g i ≠ 0 := by
  obtain ⟨t, ht⟩ := (h g).1 hg
  rw [weight, ht, Matrix.diagonal_apply_eq]
  exact Units.ne_zero _

theorem IsTorusData.weight_mul (h : IsTorusData T p a) {g g' : ComplexGL n} (hg : g ∈ T)
    (hg' : g' ∈ T) (i : Fin n) : weight p (g * g') i = weight p g i * weight p g' i := by
  have e : p * (g * g') * p⁻¹ = (p * g * p⁻¹) * (p * g' * p⁻¹) := by group
  rw [weight, e, Units.val_mul, h.diag hg, h.diag hg', Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply_eq]

theorem IsTorusData.weight_inv (h : IsTorusData T p a) {g : ComplexGL n} (hg : g ∈ T)
    (i : Fin n) : weight p g⁻¹ i = (weight p g i)⁻¹ := by
  have h1 := h.weight_mul hg (T.inv_mem hg) i
  rw [mul_inv_cancel] at h1
  have hone : weight p 1 i = 1 := by simp [weight]
  rw [hone] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

theorem IsTorusData.weight_pow (h : IsTorusData T p a) {g : ComplexGL n} (hg : g ∈ T)
    (m : ℕ) (i : Fin n) : weight p (g ^ m) i = weight p g i ^ m := by
  induction m with
  | zero => simp [weight]
  | succ m ih => rw [pow_succ, h.weight_mul (T.pow_mem hg m) hg, ih, pow_succ]

theorem IsTorusData.eq_of_weight (h : IsTorusData T p a) {g g' : ComplexGL n} (hg : g ∈ T)
    (hg' : g' ∈ T) (hw : weight p g = weight p g') : g = g' := by
  have e : p * g * p⁻¹ = p * g' * p⁻¹ := Units.ext (by rw [h.diag hg, h.diag hg', hw])
  simpa using e

/-- An element of the torus commutes with `x` iff its weights agree along the nonzero entries
of `p x p⁻¹`. -/
theorem IsTorusData.commute_iff (h : IsTorusData T p a) {t : ComplexGL n} (ht : t ∈ T)
    (x : ComplexGL n) :
    x * t = t * x ↔ ∀ i j, (p * x * p⁻¹).val i j ≠ 0 → weight p t i = weight p t j :=
  commute_iff_of_diag (h.diag ht)

theorem IsTorusData.mul_comm (h : IsTorusData T p a) {t t' : ComplexGL n} (ht : t ∈ T)
    (ht' : t' ∈ T) : t * t' = t' * t :=
  (h.commute_iff ht' t).2 fun i j hij => by
    rw [h.diag ht, Matrix.diagonal_apply] at hij
    split_ifs at hij with hij'
    · rw [hij']
    · exact absurd rfl hij

/-- Conjugation by a normalizing element permutes the weights along the nonzero entries. -/
theorem IsTorusData.weight_conj (h : IsTorusData T p a) {g t : ComplexGL n}
    (hg : g ∈ Subgroup.normalizer (T : Set (ComplexGL n))) (ht : t ∈ T) {k i : Fin n}
    (hki : (p * g * p⁻¹).val k i ≠ 0) : weight p (g * t * g⁻¹) k = weight p t i := by
  have hgt : g * t * g⁻¹ ∈ T := (Subgroup.mem_normalizer_iff.1 hg t).1 ht
  have e : (p * (g * t * g⁻¹) * p⁻¹) * (p * g * p⁻¹) = (p * g * p⁻¹) * (p * t * p⁻¹) := by
    group
  have e' : ((p * (g * t * g⁻¹) * p⁻¹).val * (p * g * p⁻¹).val) k i =
      ((p * g * p⁻¹).val * (p * t * p⁻¹).val) k i := by
    rw [← Units.val_mul, ← Units.val_mul, e]
  rw [h.diag hgt, h.diag ht, Matrix.diagonal_mul, Matrix.mul_diagonal] at e'
  exact mul_right_cancel₀ hki (e'.trans (_root_.mul_comm _ _))

end Torus

/-- Every invertible matrix has a permutation pattern of nonzero entries. -/
theorem exists_perm_ne_zero (g : ComplexGL n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, g.val (σ i) i ≠ 0 := by
  have hdet : g.val.det ≠ 0 := ((Units.isUnit g).map Matrix.detMonoidHom).ne_zero
  rw [Matrix.det_apply] at hdet
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  refine ⟨σ, fun i hi => hσ ?_⟩
  rw [Finset.prod_eq_zero (f := fun j => g.val (σ j) j) (Finset.mem_univ i) hi, smul_zero]

section Torus

variable {r : ℕ} {T : Subgroup (ComplexGL n)} {p : ComplexGL n} {a : Fin n → Fin r → ℤ}

theorem IsTorusData.normalizerMonoidHom_eq (h : IsTorusData T p a)
    {g g' : Subgroup.normalizer (T : Set (ComplexGL n))} {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i, (p * g * p⁻¹).val (σ i) i ≠ 0) (hσ' : ∀ i, (p * g' * p⁻¹).val (σ i) i ≠ 0) :
    T.normalizerMonoidHom g = T.normalizerMonoidHom g' := by
  refine MulEquiv.ext fun t => Subtype.ext ?_
  change (g : ComplexGL n) * t * (g : ComplexGL n)⁻¹ = g' * t * (g' : ComplexGL n)⁻¹
  apply h.eq_of_weight ((Subgroup.mem_normalizer_iff.1 g.2 t).1 t.2)
    ((Subgroup.mem_normalizer_iff.1 g'.2 t).1 t.2)
  funext k
  obtain ⟨i, rfl⟩ := σ.surjective k
  rw [h.weight_conj g.2 t.2 (hσ i), h.weight_conj g'.2 t.2 (hσ' i)]

/-- Conjugation by the normalizer of a diagonalized torus induces finitely many
automorphisms. -/
theorem IsTorusData.finite_range_normalizerMonoidHom (h : IsTorusData T p a) :
    (Set.range T.normalizerMonoidHom).Finite := by
  classical
  choose σ hσ using fun g : ComplexGL n => exists_perm_ne_zero (p * g * p⁻¹)
  let Ψ : Equiv.Perm (Fin n) → MulAut T := fun τ =>
    if hτ : ∃ g : Subgroup.normalizer (T : Set (ComplexGL n)), σ g = τ then
      T.normalizerMonoidHom hτ.choose
    else 1
  refine (Set.finite_range Ψ).subset ?_
  rintro _ ⟨g, rfl⟩
  refine ⟨σ g, ?_⟩
  have hτ : ∃ g' : Subgroup.normalizer (T : Set (ComplexGL n)), σ g' = σ g := ⟨g, rfl⟩
  simp only [Ψ, hτ, ↓reduceDIte]
  refine h.normalizerMonoidHom_eq (σ := σ g) (fun i => ?_) (hσ g)
  have := hσ hτ.choose i
  rwa [hτ.choose_spec] at this

end Torus

section Characters

open Elliptic.DualRealization

variable {X : Type*} [AddCommGroup X] {r : ℕ}

theorem char_ext (b : Module.Basis (Fin r) ℤ X) {z z' : Multiplicative X →* ℂˣ}
    (h : ∀ k, z (ofAdd (b k)) = z' (ofAdd (b k))) : z = z' := by
  refine MonoidHom.ext fun x => ?_
  rw [← ofAdd_toAdd x, char_apply_eq_prod b z, char_apply_eq_prod b z']
  simp only [h]

/-- A one-parameter family of characters from `1` to a given character, constant on the basis
vectors where the character is trivial. -/
theorem exists_char_path (b : Module.Basis (Fin r) ℤ X) (χ : Multiplicative X →* ℂˣ)
    (S : Set (Fin r)) (hS : ∀ i ∈ S, χ (ofAdd (b i)) = 1) :
    ∃ Ψ : ℝ → (Multiplicative X →* ℂˣ), Ψ 0 = 1 ∧ Ψ 1 = χ ∧
      (∀ c, ∀ i ∈ S, Ψ c (ofAdd (b i)) = 1) ∧
      ∀ x, Continuous fun c => (Ψ c (ofAdd x) : ℂ) := by
  classical
  let v : ℝ → Fin r → ℂˣ := fun c i => if i ∈ S then 1 else
    Units.mk0 (Complex.exp (c * Complex.log (χ (ofAdd (b i))))) (Complex.exp_ne_zero _)
  refine ⟨fun c => charOfBasis b (v c), ?_, ?_, ?_, ?_⟩
  · refine char_ext b fun i => ?_
    rw [charOfBasis_basis]
    by_cases hi : i ∈ S
    · simp [v, hi]
    · ext
      simp [v, hi]
  · refine char_ext b fun i => ?_
    rw [charOfBasis_basis]
    by_cases hi : i ∈ S
    · simp [v, hi, hS i hi]
    · ext
      simp [v, hi, Complex.exp_log (Units.ne_zero _)]
  · intro c i hi
    rw [charOfBasis_basis]
    simp [v, hi]
  · intro x
    have e : ∀ c, (charOfBasis b (v c) (ofAdd x) : ℂ) =
        ∏ i, ((v c i : ℂˣ) : ℂ) ^ (b.repr x i) := by
      intro c
      rw [char_apply_eq_prod b, Units.coe_prod]
      simp only [charOfBasis_basis, Units.val_zpow_eq_zpow_val]
    simp only [e]
    refine continuous_finsetProd _ fun i _ => ?_
    refine Continuous.zpow₀ ?_ _ fun c => Or.inl (Units.ne_zero _)
    by_cases hi : i ∈ S
    · simp only [v, hi, ite_true, Units.val_one]
      exact continuous_const
    · simp only [v, hi, ite_false, Units.val_mk0]
      fun_prop

/-- Lattice saturation in the form needed for component groups: a fixed power of every
character trivial on a sublattice can be joined to `1` through such characters. -/
theorem exists_pow_char_path (b : Module.Basis (Fin r) ℤ X) (N : Submodule ℤ X) :
    ∃ k : ℕ, 0 < k ∧ ∀ χ : Multiplicative X →* ℂˣ, (∀ x ∈ N, χ (ofAdd x) = 1) →
      ∃ Ψ : ℝ → (Multiplicative X →* ℂˣ), Ψ 0 = 1 ∧ Ψ 1 = χ ^ k ∧
        (∀ c, ∀ x ∈ N, Ψ c (ofAdd x) = 1) ∧ ∀ x, Continuous fun c => (Ψ c (ofAdd x) : ℂ) := by
  classical
  obtain ⟨m, snf⟩ := N.smithNormalForm b
  have ha : ∀ l, snf.a l ≠ 0 := by
    intro l hl
    have h0 := snf.snf l
    rw [hl, zero_smul] at h0
    exact snf.bN.ne_zero l (Subtype.ext h0)
  refine ⟨∏ l, (snf.a l).natAbs, Finset.prod_pos fun l _ => Int.natAbs_pos.2 (ha l), ?_⟩
  intro χ hχ
  have hk : ∀ l, (χ ^ (∏ l, (snf.a l).natAbs)) (ofAdd (snf.bM (snf.f l))) = 1 := by
    intro l
    have h1 : χ (ofAdd (snf.bM (snf.f l))) ^ snf.a l = 1 := by
      rw [← map_zpow, ← ofAdd_zsmul, ← snf.snf l]
      exact hχ _ (snf.bN l).2
    have h2 : orderOf (χ (ofAdd (snf.bM (snf.f l)))) ∣ ∏ l, (snf.a l).natAbs :=
      (Int.natCast_dvd.1 (orderOf_dvd_iff_zpow_eq_one.2 h1)).trans
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ l))
    rw [MonoidHom.pow_apply]
    exact orderOf_dvd_iff_pow_eq_one.1 h2
  obtain ⟨Ψ, h0, h1, hS, hc⟩ := exists_char_path snf.bM (χ ^ (∏ l, (snf.a l).natAbs))
    (Set.range snf.f) (by rintro _ ⟨l, rfl⟩; exact hk l)
  refine ⟨Ψ, h0, h1, fun c x hx => ?_, hc⟩
  rw [char_apply_eq_prod snf.bM]
  refine Finset.prod_eq_one fun i _ => ?_
  by_cases hi : i ∈ Set.range snf.f
  · rw [hS c i hi, one_zpow]
  · rw [snf.repr_eq_zero_of_notMem_range ⟨x, hx⟩ hi, zpow_zero]

end Characters

section TorusElements

open Elliptic.DualRealization

variable {r : ℕ} {T : Subgroup (ComplexGL n)} {p : ComplexGL n} {a : Fin n → Fin r → ℤ}

/-- The element whose weights are the values of a character on the weight vectors. -/
def torusElt (p : ComplexGL n) (a : Fin n → Fin r → ℤ)
    (χ : Multiplicative (Fin r → ℤ) →* ℂˣ) : ComplexGL n :=
  p⁻¹ * diagUnit (fun i => χ (ofAdd (a i))) * p

theorem conj_torusElt (χ : Multiplicative (Fin r → ℤ) →* ℂˣ) :
    (p * torusElt p a χ * p⁻¹).val = Matrix.diagonal (fun i => (χ (ofAdd (a i)) : ℂ)) := by
  have e : p * torusElt p a χ * p⁻¹ = diagUnit (fun i => χ (ofAdd (a i))) := by
    simp only [torusElt]
    group
  rw [e, diagUnit_val]

theorem weight_torusElt (χ : Multiplicative (Fin r → ℤ) →* ℂˣ) (i : Fin n) :
    weight p (torusElt p a χ) i = χ (ofAdd (a i)) := by
  rw [weight, conj_torusElt, Matrix.diagonal_apply_eq]

theorem torusElt_one : torusElt p a 1 = 1 := by
  have e : (fun i => (1 : Multiplicative (Fin r → ℤ) →* ℂˣ) (ofAdd (a i))) = 1 := by
    funext i
    rfl
  rw [torusElt, e, map_one, mul_one, inv_mul_cancel]

theorem torusElt_inv (χ : Multiplicative (Fin r → ℤ) →* ℂˣ) :
    (torusElt p a χ)⁻¹ = torusElt p a χ⁻¹ := by
  have e : (fun i => (χ⁻¹) (ofAdd (a i))) = (fun i => χ (ofAdd (a i)))⁻¹ := by
    funext i
    rfl
  rw [torusElt, torusElt, e, map_inv]
  group

theorem IsTorusData.torusElt_mem (h : IsTorusData T p a) (χ : Multiplicative (Fin r → ℤ) →* ℂˣ) :
    torusElt p a χ ∈ T := by
  refine (h _).2 ⟨fun k => χ (ofAdd (Pi.basisFun ℤ (Fin r) k)), ?_⟩
  rw [conj_torusElt]
  congr 1
  funext i
  rw [char_apply_eq_prod (Pi.basisFun ℤ (Fin r)) χ (a i)]
  simp only [Pi.basisFun_repr]

theorem IsTorusData.exists_torusElt (h : IsTorusData T p a) {g : ComplexGL n} (hg : g ∈ T) :
    ∃ χ, torusElt p a χ = g := by
  obtain ⟨t, ht⟩ := (h g).1 hg
  refine ⟨charOfBasis (Pi.basisFun ℤ (Fin r)) t, h.eq_of_weight (h.torusElt_mem _) hg ?_⟩
  funext i
  rw [weight_torusElt, weight, ht, Matrix.diagonal_apply_eq,
    char_apply_eq_prod (Pi.basisFun ℤ (Fin r))]
  simp only [charOfBasis_basis, Pi.basisFun_repr]

theorem IsTorusData.torusElt_pow (h : IsTorusData T p a) (χ : Multiplicative (Fin r → ℤ) →* ℂˣ)
    (m : ℕ) : torusElt p a (χ ^ m) = torusElt p a χ ^ m := by
  refine h.eq_of_weight (h.torusElt_mem _) (T.pow_mem (h.torusElt_mem _) m) ?_
  funext i
  rw [h.weight_pow (h.torusElt_mem _), weight_torusElt, weight_torusElt, MonoidHom.pow_apply,
    Units.val_pow_eq_pow_val]

theorem continuous_val_torusElt (Ψ : ℝ → (Multiplicative (Fin r → ℤ) →* ℂˣ))
    (hΨ : ∀ x, Continuous fun c => (Ψ c (ofAdd x) : ℂ)) :
    Continuous fun c => (torusElt p a (Ψ c)).val := by
  simp only [torusElt, Units.val_mul, diagUnit_val]
  exact (continuous_const.matrix_mul
    (Continuous.matrix_diagonal (continuous_pi fun i => hΨ (a i)))).matrix_mul continuous_const

theorem continuous_torusElt (Ψ : ℝ → (Multiplicative (Fin r → ℤ) →* ℂˣ))
    (hΨ : ∀ x, Continuous fun c => (Ψ c (ofAdd x) : ℂ)) :
    Continuous fun c => torusElt p a (Ψ c) := by
  rw [Units.continuous_iff]
  refine ⟨continuous_val_torusElt Ψ hΨ, ?_⟩
  simp only [torusElt_inv]
  refine continuous_val_torusElt (fun c => (Ψ c)⁻¹) fun x => ?_
  have e : ∀ c, ((Ψ c)⁻¹ (ofAdd x) : ℂ) = (Ψ c (ofAdd (-x)) : ℂ) := by
    intro c
    rw [ofAdd_neg, map_inv]
    rfl
  simp only [e]
  exact hΨ (-x)

/-- A diagonalized torus lies in the identity component of itself. -/
theorem IsTorusData.mem_connectedComponentIn (h : IsTorusData T p a) {g : ComplexGL n}
    (hg : g ∈ T) : g ∈ connectedComponentIn (T : Set (ComplexGL n)) 1 := by
  obtain ⟨χ, rfl⟩ := h.exists_torusElt hg
  obtain ⟨Ψ, h0, h1, -, hc⟩ := exists_char_path (Pi.basisFun ℤ (Fin r)) χ ∅ (by simp)
  have hγc : Continuous fun c => torusElt p a (Ψ c) := continuous_torusElt Ψ hc
  have hsub := (isPreconnected_Icc.image _ hγc.continuousOn).subset_connectedComponentIn
    (x := 1) ⟨0, Set.left_mem_Icc.2 zero_le_one, by simp [h0, torusElt_one]⟩
    (Set.image_subset_iff.2 fun c _ => h.torusElt_mem (Ψ c))
  exact hsub ⟨1, Set.right_mem_Icc.2 zero_le_one, by simp [h1]⟩

/-- The elements of the torus whose weights agree along the index pairs in `E`. -/
def weightEqSet (T : Subgroup (ComplexGL n)) (p : ComplexGL n) (E : Set (Fin n × Fin n)) :
    Set (ComplexGL n) :=
  {g | g ∈ T ∧ ∀ ij ∈ E, weight p g ij.1 = weight p g ij.2}

/-- A fixed power of every element of `weightEqSet T p E` lies in its identity component. -/
theorem IsTorusData.exists_pow_mem_connectedComponentIn (h : IsTorusData T p a)
    (E : Set (Fin n × Fin n)) :
    ∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, ∀ g ∈ weightEqSet T p E,
      g ^ (k * m) ∈ connectedComponentIn (weightEqSet T p E) 1 := by
  classical
  let N : Submodule ℤ (Fin r → ℤ) :=
    Submodule.span ℤ ((fun ij : Fin n × Fin n => a ij.1 - a ij.2) '' E)
  obtain ⟨k, hk, hpath⟩ := exists_pow_char_path (Pi.basisFun ℤ (Fin r)) N
  refine ⟨k, hk, fun m g hg => ?_⟩
  obtain ⟨χ, rfl⟩ := h.exists_torusElt hg.1
  have hχ : ∀ x ∈ N, χ (ofAdd x) = 1 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ij, hij, rfl⟩ := hx
      have e := hg.2 ij hij
      rw [weight_torusElt, weight_torusElt] at e
      rw [ofAdd_sub, map_div, Units.ext e, div_self']
    | zero => rw [ofAdd_zero, map_one]
    | add x y _ _ hx hy => rw [ofAdd_add, map_mul, hx, hy, mul_one]
    | smul c x _ hx => rw [ofAdd_zsmul, map_zpow, hx, one_zpow]
  obtain ⟨Ψ, h0, h1, hN, hc⟩ := hpath χ hχ
  let γ : ℝ → ComplexGL n := fun c => torusElt p a (Ψ c ^ m)
  have hγc : Continuous γ := continuous_torusElt _ fun x => by
    have e : ∀ c, (((Ψ c ^ m) (ofAdd x) : ℂˣ) : ℂ) = (Ψ c (ofAdd x) : ℂ) ^ m := by
      intro c
      rw [MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
    simp only [e]
    exact (hc x).pow m
  have hγD : ∀ c, γ c ∈ weightEqSet T p E := by
    intro c
    refine ⟨h.torusElt_mem _, fun ij hij => ?_⟩
    rw [weight_torusElt, weight_torusElt]
    have e := hN c _ (Submodule.subset_span ⟨ij, hij, rfl⟩)
    rw [ofAdd_sub, map_div, div_eq_one] at e
    rw [MonoidHom.pow_apply, MonoidHom.pow_apply, e]
  have hsub := (isPreconnected_Icc.image γ hγc.continuousOn).subset_connectedComponentIn
    (x := 1) (F := weightEqSet T p E)
    ⟨0, Set.left_mem_Icc.2 zero_le_one, by
      show torusElt p a (Ψ 0 ^ m) = 1
      rw [h0, h.torusElt_pow, torusElt_one, one_pow]⟩
    (Set.image_subset_iff.2 fun c _ => hγD c)
  refine hsub ⟨1, Set.right_mem_Icc.2 zero_le_one, ?_⟩
  simp only [γ, h1, ← pow_mul, h.torusElt_pow]

/-- A uniform exponent for all the sets `weightEqSet T p E`. -/
theorem IsTorusData.exists_pow_mem_connectedComponentIn_uniform (h : IsTorusData T p a) :
    ∃ K : ℕ, 0 < K ∧ ∀ (E : Set (Fin n × Fin n)) (m : ℕ), ∀ g ∈ weightEqSet T p E,
      g ^ (K * m) ∈ connectedComponentIn (weightEqSet T p E) 1 := by
  classical
  choose k hk hkE using h.exists_pow_mem_connectedComponentIn
  refine ⟨∏ E, k E, Finset.prod_pos fun E _ => hk E, fun E m g hg => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem k (Finset.mem_univ E)
  rw [hc, mul_assoc]
  exact hkE E (c * m) g hg

end TorusElements

section Conjugation

theorem mem_map_conj {G : Subgroup (ComplexGL n)} {x y : ComplexGL n} :
    y ∈ G.map (MulAut.conj x).toMonoidHom ↔ x⁻¹ * y * x ∈ G := by
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]

/-- Zariski closed subgroups stay Zariski closed under conjugation. -/
theorem Algebraic.map_conj {G : Subgroup (ComplexGL n)} (hG : Algebraic G) (x : ComplexGL n) :
    Algebraic (G.map (MulAut.conj x).toMonoidHom) := by
  intro y hy
  rw [mem_map_conj]
  apply hG
  intro q hq
  let L : Fin n × Fin n → MvPolynomial (Fin n × Fin n) ℂ := fun ij =>
    ∑ k, ∑ l, MvPolynomial.C ((x⁻¹).val ij.1 k * x.val l ij.2) * MvPolynomial.X (k, l)
  have hL : ∀ g : ComplexGL n, (fun ij => MvPolynomial.eval (fun kl => g.val kl.1 kl.2) (L ij)) =
      fun ij => (x⁻¹ * g * x).val ij.1 ij.2 := by
    intro g
    funext ij
    simp only [L, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Units.val_mul,
      Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have key' : ∀ (g : ComplexGL n) (q' : MvPolynomial (Fin n × Fin n) ℂ),
      MvPolynomial.eval (fun kl => g.val kl.1 kl.2) (MvPolynomial.bind₁ L q') =
        MvPolynomial.eval (fun ij => (x⁻¹ * g * x).val ij.1 ij.2) q' := by
    intro g q'
    induction q' using MvPolynomial.induction_on with
    | C c => simp
    | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X p₁ i h₁ =>
      simp only [map_mul, h₁, MvPolynomial.bind₁_X_right, MvPolynomial.eval_X]
      rw [congrFun (hL g) i]
  have key := fun g => key' g q
  rw [← key]
  refine hy _ fun z hz => ?_
  rw [key]
  rw [mem_map_conj] at hz
  exact hq _ hz

theorem IsMatrixTorus.map_conj {S : Subgroup (ComplexGL n)} (hS : IsMatrixTorus S)
    (x : ComplexGL n) : IsMatrixTorus (S.map (MulAut.conj x).toMonoidHom) := by
  obtain ⟨r, p, a, h⟩ := hS
  refine ⟨r, p * x⁻¹, a, fun g => ?_⟩
  rw [mem_map_conj, h]
  have e : p * (x⁻¹ * g * x) * p⁻¹ = p * x⁻¹ * g * (p * x⁻¹)⁻¹ := by group
  rw [e]

theorem map_conj_map_conj_inv (S : Subgroup (ComplexGL n)) (x : ComplexGL n) :
    (S.map (MulAut.conj x⁻¹).toMonoidHom).map (MulAut.conj x).toMonoidHom = S := by
  ext y
  rw [mem_map_conj, mem_map_conj]
  constructor <;> intro h
  · simpa [mul_assoc] using h
  · simpa [mul_assoc] using h

theorem IsMaximalMatrixTorus.map_conj {G S : Subgroup (ComplexGL n)}
    (hS : IsMaximalMatrixTorus G S) (x : ComplexGL n) :
    IsMaximalMatrixTorus (G.map (MulAut.conj x).toMonoidHom)
      (S.map (MulAut.conj x).toMonoidHom) := by
  refine ⟨IsMatrixTorus.map_conj hS.1 x, Subgroup.map_mono hS.2.1, fun U hU hSU hUG => ?_⟩
  have h1 : S ≤ U.map (MulAut.conj x⁻¹).toMonoidHom := by
    intro s hs
    rw [mem_map_conj, inv_inv]
    exact hSU (mem_map_conj.2 (by simpa [mul_assoc] using hs))
  have h2 : U.map (MulAut.conj x⁻¹).toMonoidHom ≤ G := by
    intro u hu
    rw [mem_map_conj, inv_inv] at hu
    have := hUG hu
    rw [mem_map_conj] at this
    simpa [mul_assoc] using this
  have := hS.2.2 _ (IsMatrixTorus.map_conj hU x⁻¹) h1 h2
  rw [← this, map_conj_map_conj_inv]

end Conjugation

end Langlands.Stabilization.Ordinary.EllipticTorus
