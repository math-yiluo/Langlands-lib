import Langlands.Representation.GLHighestWeight.Fischer
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Int.Interval

/-!
# The Lie span of a product of leading minors

For a field `L` and exponents `e`, `lieSpan L e` is the smallest subspace of `L[x_{i,r,c}]`
containing `f = hwPoly e` and stable under all the derivations `D_Z`. It equals the span of `f`
under the lowering derivations `D_{E^{(i)}_{ab}}`, `a > b` (`lieSpan_eq_lowerSpan`), so its
elements are `c f` plus polynomials of smaller height (`lieSpan_le_sup`), where the height of
`x_{i,r,c}` is `-c`. A subspace of the Lie span stable under the derivations contains the top
height component of each of its elements (`component_mem_of_isDerStable`), when `L` has
characteristic zero.
-/

noncomputable section

open MvPolynomial

set_option autoImplicit false

namespace Langlands.Representation.GLHighestWeight

variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}

section Field

variable (L : Type*) [Field L] (e : I → Fin n → ℕ)

/-- `M` is stable under all the derivations `D_Z`. -/
def IsDerStable (M : Submodule L (MvPolynomial (Var I n) L)) : Prop :=
  ∀ (Z : I → Matrix (Fin n) (Fin n) L), ∀ p ∈ M, der Z p ∈ M

/-- The smallest subspace containing `hwPoly e` and stable under all `D_Z`. -/
def lieSpan : Submodule L (MvPolynomial (Var I n) L) :=
  sInf {M | hwPoly L e ∈ M ∧ IsDerStable L M}

omit [DecidableEq I] in
theorem hwPoly_mem_lieSpan : hwPoly L e ∈ lieSpan L e :=
  Submodule.mem_sInf.mpr fun _ hM => hM.1

omit [DecidableEq I] in
theorem isDerStable_lieSpan : IsDerStable L (lieSpan L e) := fun Z _ hp =>
  Submodule.mem_sInf.mpr fun M hM => hM.2 Z _ (Submodule.mem_sInf.mp hp M hM)

omit [DecidableEq I] in
variable {L e} in
theorem lieSpan_le {M : Submodule L (MvPolynomial (Var I n) L)} (hf : hwPoly L e ∈ M)
    (hM : IsDerStable L M) : lieSpan L e ≤ M :=
  sInf_le ⟨hf, hM⟩

/-- The span of `hwPoly e` under the lowering derivations `D_{E^{(i)}_{ab}}`, `b < a`. -/
def lowerSpan : Submodule L (MvPolynomial (Var I n) L) :=
  sInf {M | hwPoly L e ∈ M ∧
    ∀ (i : I) (a b : Fin n), b < a → ∀ p ∈ M, der (unit i a b) p ∈ M}

theorem hwPoly_mem_lowerSpan : hwPoly L e ∈ lowerSpan L e :=
  Submodule.mem_sInf.mpr fun _ hM => hM.1

theorem lowerSpan_lower (i : I) (a b : Fin n) (hab : b < a) (p : MvPolynomial (Var I n) L)
    (hp : p ∈ lowerSpan L e) : der (unit i a b) p ∈ lowerSpan L e :=
  Submodule.mem_sInf.mpr fun M hM => hM.2 i a b hab p (Submodule.mem_sInf.mp hp M hM)

omit [Fintype I] in
theorem unit_blockTriangular {i : I} {a b : Fin n} (hab : a ≤ b) (j : I) :
    ((unit i a b : I → Matrix (Fin n) (Fin n) L) j).BlockTriangular id := by
  intro r c hrc
  by_cases hj : j = i
  · subst hj
    have : ¬ (a = r ∧ b = c) := by
      rintro ⟨rfl, rfl⟩
      exact absurd hab (not_le.mpr hrc)
    simp only [unit, Pi.single_eq_same, Matrix.single_apply, this, ↓reduceIte]
  · simp [unit, hj]

/-- `D_{E^{(i)}_{ab}} f = 0` for `a < b`, and `D_{E^{(i)}_{aa}} f = λ_{i,a} f`. -/
theorem der_unit_hwPoly (i : I) (a b : Fin n) (hab : a ≤ b) :
    der (unit i a b) (hwPoly L e) = (if a = b then (hwWeight e i a : L) else 0) • hwPoly L e := by
  rw [der_hwPoly _ (unit_blockTriangular L hab) e]
  congr 1
  rw [Finset.sum_eq_single i]
  · by_cases h : a = b
    · subst h
      rw [Finset.sum_eq_single a]
      · simp [unit]
      · intro c _ hc
        simp [unit, Ne.symm hc]
      · simp
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ => ?_
      have : ¬ (a = c ∧ b = c) := fun h' => h (h'.1.trans h'.2.symm)
      simp [unit, this]
  · intro j _ hj
    simp [unit, hj]
  · simp

theorem der_hwPoly_mem_lowerSpan (Z : I → Matrix (Fin n) (Fin n) L) :
    der Z (hwPoly L e) ∈ lowerSpan L e := by
  rw [der_eq_sum_unit, derivation_sum_apply]
  refine Submodule.sum_mem _ fun v _ => ?_
  obtain ⟨i, a, b⟩ := v
  rw [Derivation.smul_apply]
  refine Submodule.smul_mem _ _ ?_
  rcases lt_or_ge b a with hab | hab
  · exact lowerSpan_lower L e i a b hab _ (hwPoly_mem_lowerSpan L e)
  · rw [der_unit_hwPoly L e i a b hab]
    exact Submodule.smul_mem _ _ (hwPoly_mem_lowerSpan L e)

/-- The lowering span is stable under every `D_Z`. -/
theorem isDerStable_lowerSpan : IsDerStable L (lowerSpan L e) := by
  let N : Submodule L (MvPolynomial (Var I n) L) :=
    { carrier := {y | y ∈ lowerSpan L e ∧ ∀ Z, der Z y ∈ lowerSpan L e}
      add_mem' := fun {x y} hx hy => ⟨add_mem hx.1 hy.1, fun Z => by
        rw [map_add]; exact add_mem (hx.2 Z) (hy.2 Z)⟩
      zero_mem' := ⟨zero_mem _, fun Z => by rw [map_zero]; exact zero_mem _⟩
      smul_mem' := fun c x hx => ⟨Submodule.smul_mem _ c hx.1, fun Z => by
        rw [Derivation.map_smul]; exact Submodule.smul_mem _ c (hx.2 Z)⟩ }
  have hle : lowerSpan L e ≤ N := by
    refine sInf_le ⟨⟨hwPoly_mem_lowerSpan L e, der_hwPoly_mem_lowerSpan L e⟩, ?_⟩
    intro i a b hab y hy
    refine ⟨lowerSpan_lower L e i a b hab y hy.1, fun Z => ?_⟩
    have hc := congrArg (fun D : Derivation L (MvPolynomial (Var I n) L)
      (MvPolynomial (Var I n) L) => D y) (der_commutator Z (unit i a b))
    simp only [Derivation.commutator_apply] at hc
    have : der Z (der (unit i a b) y) =
        der (unit i a b) (der Z y) + der (Z * unit i a b - unit i a b * Z) y := by
      rw [hc]; abel
    rw [this]
    exact add_mem (lowerSpan_lower L e i a b hab _ (hy.2 Z)) (hy.2 _)
  intro Z p hp
  exact (hle hp).2 Z

theorem lieSpan_eq_lowerSpan : lieSpan L e = lowerSpan L e := by
  apply le_antisymm
  · exact lieSpan_le (hwPoly_mem_lowerSpan L e) (isDerStable_lowerSpan L e)
  · exact sInf_le ⟨hwPoly_mem_lieSpan L e, fun i a b _ p hp =>
      isDerStable_lieSpan L e _ p hp⟩

/-! ### Heights -/

/-- The height weight: `x_{i,r,c}` has height `-c`. -/
def heightWeight : I → Fin n → ℤ := fun _ c => -(c : ℤ)

/-- The height of `hwPoly e`. -/
def hwHeight (e : I → Fin n → ℕ) : ℤ :=
  ∑ i, ∑ m : Fin n, e i m • ∑ c : Fin (m + 1), heightWeight i (Fin.castLE m.isLt c)

/-- The total degree of `hwPoly e`, as an integer. -/
def hwDegree (e : I → Fin n → ℕ) : ℤ :=
  ∑ i, ∑ m : Fin n, e i m • ∑ _c : Fin (m + 1), (1 : ℤ)

omit [DecidableEq I] in
theorem isWeightedHomogeneous_hwPoly_height :
    IsWeightedHomogeneous (colWeight heightWeight) (hwPoly L e) (hwHeight e) :=
  isWeightedHomogeneous_hwPoly _ e

omit [DecidableEq I] in
theorem isWeightedHomogeneous_hwPoly_degree :
    IsWeightedHomogeneous (colWeight (fun (_ : I) (_ : Fin n) => (1 : ℤ))) (hwPoly L e)
      (hwDegree e) :=
  isWeightedHomogeneous_hwPoly _ e

/-- Polynomials all of whose monomials have height smaller than that of `hwPoly e`. -/
def lowPart : Submodule L (MvPolynomial (Var I n) L) :=
  restrictSupport L {α | Finsupp.weight (colWeight heightWeight) α < hwHeight e}

omit [DecidableEq I] in
variable {L e} in
theorem mem_lowPart_of_isWeightedHomogeneous {q : MvPolynomial (Var I n) L} {h : ℤ}
    (hq : IsWeightedHomogeneous (colWeight heightWeight) q h) (hh : h < hwHeight e) :
    q ∈ lowPart L e := by
  rw [lowPart, mem_restrictSupport_iff]
  intro α hα
  have := hq (mem_support_iff.mp hα)
  simp only [Set.mem_ofPred_eq]
  rw [this]
  exact hh

theorem der_unit_mem_lowPart (i : I) (a b : Fin n) (hab : b < a) (p : MvPolynomial (Var I n) L)
    (hp : p ∈ lowPart L e) : der (unit i a b) p ∈ lowPart L e := by
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun α hα => ?_
  have hw : Finsupp.weight (colWeight heightWeight) α < hwHeight e := hp hα
  have hm := isWeightedHomogeneous_der_unit heightWeight
    (isWeightedHomogeneous_monomial (colWeight heightWeight) α (p.coeff α) rfl) i a b
  refine mem_lowPart_of_isWeightedHomogeneous hm ?_
  simp only [heightWeight]
  have : (b : ℤ) < a := by exact_mod_cast hab
  linarith

/-- Every element of the Lie span is a multiple of `hwPoly e` plus lower height terms. -/
theorem lieSpan_le_sup : lieSpan L e ≤ L ∙ hwPoly L e ⊔ lowPart L e := by
  rw [lieSpan_eq_lowerSpan]
  refine sInf_le ⟨Submodule.mem_sup_left (Submodule.mem_span_singleton_self _), ?_⟩
  intro i a b hab p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hp
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [map_add, Derivation.map_smul]
  refine Submodule.mem_sup_right (add_mem (Submodule.smul_mem _ _ ?_)
    (der_unit_mem_lowPart L e i a b hab y hy))
  refine mem_lowPart_of_isWeightedHomogeneous
    (isWeightedHomogeneous_der_unit heightWeight (isWeightedHomogeneous_hwPoly_height L e)
      i a b) ?_
  simp only [heightWeight]
  have : (b : ℤ) < a := by exact_mod_cast hab
  linarith

/-- The top height component of an element of the Lie span is a multiple of `hwPoly e`. -/
theorem component_mem_span_of_mem_lieSpan {p : MvPolynomial (Var I n) L}
    (hp : p ∈ lieSpan L e) :
    weightedHomogeneousComponent (colWeight heightWeight) (hwHeight e) p ∈ L ∙ hwPoly L e := by
  classical
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp (lieSpan_le_sup L e hp)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  have hy0 : weightedHomogeneousComponent (colWeight heightWeight) (hwHeight e) y = 0 := by
    ext α
    rw [coeff_weightedHomogeneousComponent]
    split_ifs with h
    · have h0 : y.coeff α = 0 := by
        by_contra hα
        have := hy (mem_support_iff.mpr hα)
        simp only [Set.mem_ofPred_eq] at this
        omega
      simp [h0]
    · simp
  rw [map_add, map_smul, hy0, add_zero,
    (isWeightedHomogeneous_hwPoly_height L e).weightedHomogeneousComponent_same]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- The Lie span consists of homogeneous polynomials of the total degree of `hwPoly e`. -/
theorem isWeightedHomogeneous_of_mem_lieSpan {p : MvPolynomial (Var I n) L}
    (hp : p ∈ lieSpan L e) :
    IsWeightedHomogeneous (colWeight (fun (_ : I) (_ : Fin n) => (1 : ℤ))) p (hwDegree e) := by
  rw [← mem_weightedHomogeneousSubmodule]
  refine lieSpan_le ?_ ?_ hp
  · rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_hwPoly_degree L e
  · intro Z q hq
    rw [der_eq_sum_unit, derivation_sum_apply]
    refine Submodule.sum_mem _ fun v _ => ?_
    rw [Derivation.smul_apply]
    refine Submodule.smul_mem _ _ ?_
    rw [mem_weightedHomogeneousSubmodule] at hq ⊢
    have := isWeightedHomogeneous_der_unit _ hq v.1 v.2.1 v.2.2
    simpa using this

end Field

/-! ### Projection to the top height -/

section Projection

variable {L : Type*} [Field L] [CharZero L] (e : I → Fin n → ℕ)

/-- The height derivation `D_H` with `H_i = diag(0, -1, …, -(n-1))`. -/
def heightDer : Module.End L (MvPolynomial (Var I n) L) :=
  (der fun i => Matrix.diagonal fun c => ((heightWeight i c : ℤ) : L)).toLinearMap

omit [CharZero L] in
theorem aeval_heightDer_of_isWeightedHomogeneous (Q : Polynomial L)
    {q : MvPolynomial (Var I n) L} {h : ℤ}
    (hq : IsWeightedHomogeneous (colWeight heightWeight) q h) :
    Polynomial.aeval (heightDer (I := I) (n := n) (L := L)) Q q = Q.eval (h : L) • q := by
  have hH : heightDer (I := I) (n := n) (L := L) q = (h : L) • q :=
    der_diagonal_of_isWeightedHomogeneous heightWeight hq
  have hpow : ∀ m : ℕ, (heightDer (I := I) (n := n) (L := L) ^ m) q = (h : L) ^ m • q := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hH, smul_smul, pow_succ]
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => simp [map_add, hP, hQ, add_smul]
  | monomial m c =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Module.End.mul_apply,
      Module.algebraMap_end_apply, hpow, smul_smul]

omit [Fintype I] [DecidableEq I] in
/-- Height bound for monomials of a homogeneous polynomial. -/
private theorem height_mem_Icc {α : Var I n →₀ ℕ} {D : ℤ}
    (hD : Finsupp.weight (colWeight (fun (_ : I) (_ : Fin n) => (1 : ℤ))) α = D) :
    Finsupp.weight (colWeight heightWeight) α ∈ Finset.Icc (-(n : ℤ) * D) 0 := by
  rw [Finsupp.weight_apply] at hD ⊢
  simp only [colWeight, heightWeight, nsmul_eq_mul, mul_one, mul_neg] at hD ⊢
  rw [Finset.mem_Icc]
  constructor
  · rw [← hD, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have h1 : ((v.2.2 : ℕ) : ℤ) ≤ n := by exact_mod_cast v.2.2.isLt.le
    have h2 : (0 : ℤ) ≤ α v := by exact_mod_cast Nat.zero_le _
    nlinarith
  · rw [Finsupp.sum]
    refine Finset.sum_nonpos fun v _ => ?_
    have h2 : (0 : ℤ) ≤ α v := by exact_mod_cast Nat.zero_le _
    have : (0 : ℤ) ≤ (v.2.2 : ℕ) := by exact_mod_cast Nat.zero_le _
    nlinarith

/-- A subspace of the Lie span that is stable under all `D_Z` contains the top height
component of each of its elements. -/
theorem component_mem_of_isDerStable {M : Submodule L (MvPolynomial (Var I n) L)}
    (hMN : M ≤ lieSpan L e) (hM : IsDerStable L M) {p : MvPolynomial (Var I n) L} (hp : p ∈ M) :
    weightedHomogeneousComponent (colWeight heightWeight) (hwHeight e) p ∈ M := by
  classical
  have hhom := isWeightedHomogeneous_of_mem_lieSpan L e (hMN hp)
  set T : Finset ℤ := insert (hwHeight e) (Finset.Icc (-(n : ℤ) * hwDegree e) 0)
  set Q : Polynomial L := ∏ h ∈ T.erase (hwHeight e), (Polynomial.X - Polynomial.C (h : L))
  have hsum : p = ∑ h ∈ T, weightedHomogeneousComponent (colWeight heightWeight) h p := by
    ext α
    rw [coeff_sum]
    simp only [coeff_weightedHomogeneousComponent]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · by_contra hα
      exact h (Finset.mem_insert_of_mem (height_mem_Icc (hhom hα)))
  have hQ : Polynomial.aeval (heightDer (I := I) (n := n) (L := L)) Q p =
      Q.eval ((hwHeight e : ℤ) : L) •
        weightedHomogeneousComponent (colWeight heightWeight) (hwHeight e) p := by
    conv_lhs => rw [hsum]
    rw [map_sum, ← Finset.add_sum_erase T _ (Finset.mem_insert_self _ _)]
    rw [aeval_heightDer_of_isWeightedHomogeneous Q
      (weightedHomogeneousComponent_isWeightedHomogeneous _ _)]
    rw [add_eq_left]
    refine Finset.sum_eq_zero fun h hh => ?_
    rw [aeval_heightDer_of_isWeightedHomogeneous Q
      (weightedHomogeneousComponent_isWeightedHomogeneous _ _)]
    have : Q.eval (h : L) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hh (by simp)
    rw [this, zero_smul]
  have hQ0 : Q.eval ((hwHeight e : ℤ) : L) ≠ 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun h hh => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    exact_mod_cast (Finset.ne_of_mem_erase hh).symm
  have hpow : ∀ m : ℕ, (heightDer (I := I) (n := n) (L := L) ^ m) p ∈ M := by
    intro m
    induction m with
    | zero => simpa using hp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact hM (fun i => Matrix.diagonal fun c => ((heightWeight i c : ℤ) : L)) _ ih
  have hall : ∀ P : Polynomial L, Polynomial.aeval (heightDer (I := I) (n := n) (L := L)) P p ∈ M := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add, LinearMap.add_apply]; exact add_mem hP hQ
    | monomial m c =>
      rw [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
      exact Submodule.smul_mem _ _ (hpow m)
  have hmem := hall Q
  rw [hQ] at hmem
  have := Submodule.smul_mem M (Q.eval ((hwHeight e : ℤ) : L))⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hQ0, one_smul] at this

end Projection

end Langlands.Representation.GLHighestWeight
