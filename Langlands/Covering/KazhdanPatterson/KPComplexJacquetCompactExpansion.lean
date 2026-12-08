import Langlands.Covering.KazhdanPatterson.KPComplexJacquetUniformWordBound

/-!
# Word derivatives on `U(r)` as combinations of compact word derivatives

For every word `Xs` of complex matrices there are finitely many skew-Hermitian words `D_e`,
entire functions `c_e` of the parameter and continuous functions `a_e` on `GL_r(ℂ)` such that
`(R(Xs) h)(κ) = ∑_e c_e(s) a_e(κ) (R(D_e) h)(κ)` for every `κ ∈ U(r)` and every `h` in the
principal series of `kpComplexCharacterFamily k s`, for all `s`. See the paired Markdown.
-/

noncomputable section

open scoped ComplexConjugate Manifold ContDiff Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.SeminormBound

open Langlands.Archimedean Langlands.GeneralLinear Matrix
open Langlands.NormalizedIntertwining.Archimedean (iteratedRightDerivative
  contMDiff_iteratedRightDerivative)
open Langlands.NormalizedIntertwining.Archimedean.CompactWords

variable {r : ℕ}

local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "G" => Langlands.GeneralLinear r ℂ
local notation "P" => Fin r → ℂ

/-! ### The first-order identity on `U(r)` -/

/-- The upper triangular part of `g X gᴴ`. -/
def upperConj (X : M) (g : G) : M := upperPart ((g : M) * X * (g : M)ᴴ)

/-- `gᴴ · skew(g X gᴴ) · g`, a skew-Hermitian matrix. -/
def skewConj (X : M) (g : G) : M := (g : M)ᴴ * skewPart ((g : M) * X * (g : M)ᴴ) * (g : M)

theorem skewConj_mem (X : M) (g : G) : skewConj X g ∈ compactSubmodule ℂ r := by
  change (skewConj X g)ᴴ = -skewConj X g
  simp only [skewConj, conjTranspose_mul, conjTranspose_conjTranspose, skewPart_conjTranspose,
    Matrix.mul_neg, Matrix.neg_mul, mul_assoc]

/-- The coordinates of `skewConj X g` in the basis of skew-Hermitian matrices. -/
def compactCoord (X : M) (a : Fin (Module.finrank ℝ (compactSubmodule ℂ r))) (g : G) : ℝ :=
  (compactBasis ℂ r).coord a ⟨skewConj X g, skewConj_mem X g⟩

theorem continuous_conjX (X : M) : Continuous fun g : G => (g : M) * X * (g : M)ᴴ :=
  (Units.continuous_val.mul continuous_const).mul Units.continuous_val.matrix_conjTranspose

theorem continuous_upperConj_apply (X : M) (i j : Fin r) :
    Continuous fun g : G => upperConj X g i j :=
  (continuous_apply j).comp ((continuous_apply i).comp (continuous_upperPart.comp
    (continuous_conjX X)))

theorem continuous_compactCoord (X : M) (a : Fin (Module.finrank ℝ (compactSubmodule ℂ r))) :
    Continuous (compactCoord X a) := by
  have hW : Continuous (skewConj X) :=
    (Units.continuous_val.matrix_conjTranspose.mul (continuous_skewPart.comp
      (continuous_conjX X))).mul Units.continuous_val
  exact (LinearMap.continuous_of_finiteDimensional ((compactBasis ℂ r).coord a)).comp
    (hW.subtype_mk (skewConj_mem X))

/-- **The first-order identity on `U(r)`.** -/
theorem rightDerivative_eq_on_unitary {k : Fin r → ℤ} {s : P} {h : G → ℂ}
    (hh : h ∈ principalSeries ℂ r (kpComplexCharacterFamily k s)) (X : M) {κ : G}
    (hκ : κ ∈ unitaryCompact ℂ r) :
    rightDerivative (matrixModel ℂ r) X h κ =
      charDeriv k s (upperConj X κ) * h κ +
        ∑ a, (compactCoord X a κ : ℂ) *
          rightDerivative (matrixModel ℂ r) (compactDirection ℂ r a) h κ := by
  classical
  have hku : (κ : M) * (κ : M)ᴴ = 1 := by
    rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.mp hκ
  have hku' : (κ : M)ᴴ * (κ : M) = 1 := by
    rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp hκ
  have hsplit : (κ : M) * X = upperConj X κ * κ + κ * skewConj X κ := by
    have h1 : (κ : M) * skewConj X κ = skewPart ((κ : M) * X * (κ : M)ᴴ) * κ := by
      simp only [skewConj, ← mul_assoc, hku, one_mul]
    rw [h1, upperConj, ← add_mul, upperPart_add_skewPart]
    simp only [mul_assoc, hku', mul_one]
  have hup : fderiv ℝ (unitsExtension h) (κ : M) (upperConj X κ * κ) =
      charDeriv k s (upperConj X κ) * h κ :=
    fderiv_upper_mul_eq hh _ (fun i j hij => upperPart_apply_of_lt _ hij) κ
  have hskew : fderiv ℝ (unitsExtension h) (κ : M) (κ * skewConj X κ) =
      ∑ a, (compactCoord X a κ : ℂ) *
        rightDerivative (matrixModel ℂ r) (compactDirection ℂ r a) h κ := by
    rw [← rightDerivative_eq_fderiv hh.1 (skewConj X κ) κ]
    have hsum : skewConj X κ = ∑ a, compactCoord X a κ • compactDirection ℂ r a := by
      have := congrArg Subtype.val
        ((compactBasis ℂ r).sum_repr ⟨skewConj X κ, skewConj_mem X κ⟩)
      rw [Submodule.coe_sum] at this
      calc skewConj X κ = ((⟨skewConj X κ, skewConj_mem X κ⟩ : compactSubmodule ℂ r) : M) := rfl
        _ = _ := this.symm
        _ = _ := by
          simp only [Submodule.coe_smul, compactCoord, compactDirection, Module.Basis.coord_apply]
    rw [hsum, rightDerivative_sum_smul]
    simp only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul]
  rw [rightDerivative_eq_fderiv hh.1, hsplit, map_add, hup, hskew]

theorem charDeriv_eq_add (k : Fin r → ℤ) (s : P) (U : M) :
    charDeriv k s U = charDeriv k 0 U + ∑ i, s i * ((2 * (U i i).re : ℝ) : ℂ) := by
  simp only [charDeriv, Pi.zero_apply, zero_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

/-! ### Expansions -/

/-- A term `(c, a, D)` of an expansion: an entire coefficient, a continuous function on the group
and a word. -/
abbrev ExpTerm (r : ℕ) :=
  ((Fin r → ℂ) → ℂ) × (Langlands.GeneralLinear r ℂ → ℂ) × List (Matrix (Fin r) (Fin r) ℂ)

/-- An admissible term: entire coefficient, continuous function, skew-Hermitian word. -/
def ExpTerm.Good (e : ExpTerm r) : Prop :=
  Differentiable ℂ e.1 ∧ Continuous e.2.1 ∧ ∀ X ∈ e.2.2, Xᴴ = -X

/-- The value `∑_e c_e(s) a_e(κ) (R(D_e) h)(κ)` of a list of terms. -/
def expEval (l : List (ExpTerm r)) (s : P) (h : G → ℂ) (κ : G) : ℂ :=
  (l.map fun e => e.1 s * e.2.1 κ * iteratedRightDerivative ℂ e.2.2 h κ).sum

/-- `T` has an expansion on `U(r)` for the weights `k`. -/
def IsExp (k : Fin r → ℤ) (T : P → (G → ℂ) → G → ℂ) : Prop :=
  ∃ l : List (ExpTerm r), (∀ e ∈ l, e.Good) ∧
    ∀ s, ∀ h ∈ principalSeries ℂ r (kpComplexCharacterFamily k s), ∀ κ ∈ unitaryCompact ℂ r,
      T s h κ = expEval l s h κ

theorem expEval_append (l₁ l₂ : List (ExpTerm r)) (s : P) (h : G → ℂ) (κ : G) :
    expEval (l₁ ++ l₂) s h κ = expEval l₁ s h κ + expEval l₂ s h κ := by
  simp [expEval, List.map_append, List.sum_append]

theorem expEval_mul (c : P → ℂ) (a : G → ℂ) (l : List (ExpTerm r)) (s : P) (h : G → ℂ)
    (κ : G) :
    expEval (l.map fun e => ((fun s => c s * e.1 s), (fun κ => a κ * e.2.1 κ), e.2.2)) s h κ =
      c s * a κ * expEval l s h κ := by
  induction l with
  | nil => simp [expEval]
  | cons e l ih =>
    simp only [expEval, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

theorem expEval_append_word (E : M) (l : List (ExpTerm r)) (s : P) (h : G → ℂ) (κ : G) :
    expEval (l.map fun e => (e.1, e.2.1, e.2.2 ++ [E])) s h κ =
      expEval l s (rightDerivative (matrixModel ℂ r) E h) κ := by
  induction l with
  | nil => simp [expEval]
  | cons e l ih =>
    simp only [expEval, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, iteratedRightDerivative_append_singleton]

namespace IsExp

variable {k : Fin r → ℤ}

theorem congr {T T' : P → (G → ℂ) → G → ℂ} (hT : IsExp k T)
    (h : ∀ s, ∀ h ∈ principalSeries ℂ r (kpComplexCharacterFamily k s),
      ∀ κ ∈ unitaryCompact ℂ r, T' s h κ = T s h κ) : IsExp k T' := by
  obtain ⟨l, hl, hT⟩ := hT
  exact ⟨l, hl, fun s g hg κ hκ => (h s g hg κ hκ).trans (hT s g hg κ hκ)⟩

theorem zero : IsExp k fun _ _ _ => 0 :=
  ⟨[], by simp, fun _ _ _ _ _ => by simp [expEval]⟩

theorem word (D : List M) (hD : ∀ X ∈ D, Xᴴ = -X) :
    IsExp k fun _ h κ => iteratedRightDerivative ℂ D h κ :=
  ⟨[((fun _ => 1), (fun _ => 1), D)], by
    intro e he
    rw [List.mem_singleton] at he
    subst he
    exact ⟨differentiable_const _, continuous_const, hD⟩, fun _ _ _ _ _ => by simp [expEval]⟩

theorem add {T₁ T₂ : P → (G → ℂ) → G → ℂ} (h₁ : IsExp k T₁) (h₂ : IsExp k T₂) :
    IsExp k fun s h κ => T₁ s h κ + T₂ s h κ := by
  obtain ⟨l₁, hl₁, hT₁⟩ := h₁
  obtain ⟨l₂, hl₂, hT₂⟩ := h₂
  refine ⟨l₁ ++ l₂, fun e he => ?_, fun s g hg κ hκ => ?_⟩
  · rcases List.mem_append.mp he with he | he
    · exact hl₁ e he
    · exact hl₂ e he
  · dsimp only
    rw [expEval_append, hT₁ s g hg κ hκ, hT₂ s g hg κ hκ]

theorem mul {T : P → (G → ℂ) → G → ℂ} (hT : IsExp k T) {c : P → ℂ} (hc : Differentiable ℂ c)
    {a : G → ℂ} (ha : Continuous a) : IsExp k fun s h κ => c s * a κ * T s h κ := by
  obtain ⟨l, hl, hT⟩ := hT
  refine ⟨l.map fun e => ((fun s => c s * e.1 s), (fun κ => a κ * e.2.1 κ), e.2.2), ?_,
    fun s g hg κ hκ => ?_⟩
  · intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    obtain ⟨h1, h2, h3⟩ := hl e' he'
    exact ⟨hc.mul h1, ha.mul h2, h3⟩
  · dsimp only
    rw [expEval_mul, hT s g hg κ hκ]

theorem sum {ι : Type*} (t : Finset ι) {T : ι → P → (G → ℂ) → G → ℂ}
    (hT : ∀ i ∈ t, IsExp k (T i)) : IsExp k fun s h κ => ∑ i ∈ t, T i s h κ := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (zero : IsExp k fun _ _ _ => 0)
  | insert i t hi ih =>
    have h1 := hT i (Finset.mem_insert_self i t)
    have h2 := ih fun j hj => hT j (Finset.mem_insert_of_mem hj)
    refine (h1.add h2).congr fun s g _ κ _ => ?_
    rw [Finset.sum_insert hi]

theorem precomp {T : P → (G → ℂ) → G → ℂ} (hT : IsExp k T) {E : M} (hE : Eᴴ = -E) :
    IsExp k fun s h κ => T s (rightDerivative (matrixModel ℂ r) E h) κ := by
  obtain ⟨l, hl, hT⟩ := hT
  refine ⟨l.map fun e => (e.1, e.2.1, e.2.2 ++ [E]), ?_, fun s g hg κ hκ => ?_⟩
  · intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    obtain ⟨h1, h2, h3⟩ := hl e' he'
    refine ⟨h1, h2, fun X hX => ?_⟩
    rcases List.mem_append.mp hX with hX | hX
    · exact h3 X hX
    · rw [List.mem_singleton] at hX
      subst hX
      exact hE
  · dsimp only
    rw [expEval_append_word, hT s _ (rightDerivative_mem_principalSeries _ hg E) κ hκ]

end IsExp

/-- **Every word derivative on `U(r)` has an expansion** in compact word derivatives with entire
coefficients and continuous functions. -/
theorem isExp_iteratedRightDerivative (k : Fin r → ℤ) (Xs : List M) :
    IsExp k fun _ h κ => iteratedRightDerivative ℂ Xs h κ := by
  classical
  suffices H : ∀ n : ℕ, ∀ Xs : List M, Xs.length ≤ n →
      IsExp k fun _ h κ => iteratedRightDerivative ℂ Xs h κ from H _ Xs le_rfl
  intro n
  induction n with
  | zero =>
    intro Xs hXs
    rw [Nat.le_zero, List.length_eq_zero_iff] at hXs
    subst hXs
    exact IsExp.word [] (by simp)
  | succ n ih =>
    intro Xs hXs
    rcases Xs with _ | ⟨X, Xs⟩
    · exact IsExp.word [] (by simp)
    · have hlen : Xs.length ≤ n := Nat.le_of_succ_le_succ hXs
      have h0 := ih Xs hlen
      have h1 : ∀ (a : Fin (Module.finrank ℝ (compactSubmodule ℂ r))) (i : Fin Xs.length),
          IsExp k fun _ h κ => iteratedRightDerivative ℂ
            (Xs.set i (compactDirection ℂ r a * Xs.get i - Xs.get i * compactDirection ℂ r a))
            h κ := fun a i => ih _ (by rw [List.length_set]; exact hlen)
      have hA : IsExp k fun s h κ =>
          (fun _ => (1 : ℂ)) s * (fun κ => charDeriv k 0 (upperConj X κ)) κ *
            iteratedRightDerivative ℂ Xs h κ := by
        refine h0.mul (differentiable_const _) ?_
        unfold charDeriv
        refine continuous_finsetSum _ fun i _ => ?_
        refine Continuous.add ?_ (continuous_const.mul ?_)
        · exact (continuous_const.mul (Complex.continuous_ofReal.comp
            (Complex.continuous_re.comp (continuous_upperConj_apply X i i)))).mul continuous_const
        · exact Complex.continuous_ofReal.comp
            (Complex.continuous_im.comp (continuous_upperConj_apply X i i))
      have hB : IsExp k fun s h κ => ∑ i ∈ (Finset.univ : Finset (Fin r)),
          (fun s : P => s i) s * (fun κ => (((2 * (upperConj X κ i i).re : ℝ)) : ℂ)) κ *
            iteratedRightDerivative ℂ Xs h κ :=
        IsExp.sum _ fun i _ => h0.mul (differentiable_apply i)
          (Complex.continuous_ofReal.comp (continuous_const.mul
            (Complex.continuous_re.comp (continuous_upperConj_apply X i i))))
      have hC : IsExp k fun s h κ =>
          ∑ a ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ (compactSubmodule ℂ r)))),
            (fun _ => (1 : ℂ)) s * (fun κ => (compactCoord X a κ : ℂ)) κ *
              (iteratedRightDerivative ℂ Xs
                  (rightDerivative (matrixModel ℂ r) (compactDirection ℂ r a) h) κ +
                ∑ i ∈ (Finset.univ : Finset (Fin Xs.length)), iteratedRightDerivative ℂ
                  (Xs.set i (compactDirection ℂ r a * Xs.get i -
                    Xs.get i * compactDirection ℂ r a)) h κ) :=
        IsExp.sum _ fun a _ => ((h0.precomp (compactDirection_conjTranspose a)).add
          (IsExp.sum _ fun i _ => h1 a i)).mul (differentiable_const _)
            (Complex.continuous_ofReal.comp (continuous_compactCoord X a))
      refine ((hA.add hB).add hC).congr fun s h hh κ hκ => ?_
      have hmem := iteratedRightDerivative_mem_principalSeries hh Xs
      have hE : ∀ a, rightDerivative (matrixModel ℂ r) (compactDirection ℂ r a)
          (iteratedRightDerivative ℂ Xs h) κ =
            iteratedRightDerivative ℂ Xs
              (rightDerivative (matrixModel ℂ r) (compactDirection ℂ r a) h) κ +
            ∑ i : Fin Xs.length, iteratedRightDerivative ℂ
              (Xs.set i (compactDirection ℂ r a * Xs.get i -
                Xs.get i * compactDirection ℂ r a)) h κ := by
        intro a
        rw [← iteratedRightDerivative_cons, iteratedRightDerivative_cons_eq hh.1, Pi.add_apply,
          Finset.sum_apply]
      rw [iteratedRightDerivative_cons, rightDerivative_eq_on_unitary hmem X hκ,
        charDeriv_eq_add, add_mul, Finset.sum_mul]
      simp only [one_mul, hE]

end Langlands.KazhdanPatterson.SeminormBound
