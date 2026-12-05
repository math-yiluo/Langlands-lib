import Langlands.BushnellKutzko.SplitTypeJacquet.IntegralOrder
import Langlands.BaseChange.ConcordantScalarTranslate
import Langlands.TraceFormula.AbstractSimpleWeightedStatement

/-! # Parahoric functions at `η (1 + γ'')` and Lie parahoric functions at `γ''`

For a block function `blk`, the parahoric subgroup `J0 blk` of `GL_n(F)` is the group of units of
the block-triangular order `{x | InOrd blk x}`, and Waldspurger's Lie parahoric function `f_α`
is supported on the invertible elements of that order. This module proves that an element of the
order whose determinant is a unit lies in `J0 blk` (Cayley–Hamilton), and deduces Waldspurger's
equality VII 5 (3): if `γ = η (1 + γ'')` with `η ≡ 1` modulo the maximal ideal of `F` and
`det γ` a unit, then `γ` and `γ''` have the same centralizer, `x⁻¹ γ x ∈ J0 blk` exactly when
`x⁻¹ γ'' x` lies in the order (its determinant having the valuation of `det γ''`), and the
weighted orbital integral of a multiple of `1_{J0 blk}` at `γ` equals the weighted orbital
integral at `γ''` of the same multiple of the indicator of the order cut down to the determinant
valuation of `γ''`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open ValuativeRel Matrix MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.BushnellKutzko.SplitTypeJacquet

universe u

namespace CyclicInductionLieParahoricShift

section Order

variable {F : Type u} [Field F] [ValuativeRel F] {ι : Type*} {blk : ι → ℕ}

/-- The block-triangular order is stable under multiplication by integral scalars. -/
theorem inOrd_smul {c : F} (hc : valuation F c ≤ 1) {x : Matrix ι ι F}
    (hx : InOrd blk x) : InOrd blk (c • x) := fun p q => by
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul]
  exact ⟨mul_le_one' hc (hx p q).1,
    fun h => lt_of_le_of_lt (mul_le_of_le_one_left' hc) ((hx p q).2 h)⟩

/-- Multiplication by a scalar of valuation one preserves and reflects the order. -/
theorem inOrd_smul_iff {c : F} (hc : valuation F c = 1) {x : Matrix ι ι F} :
    InOrd blk (c • x) ↔ InOrd blk x := by
  unfold InOrd
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul, hc, one_mul]

/-- A matrix lies in the order exactly when its sum with `1` does. -/
theorem inOrd_one_add_iff [DecidableEq ι] {x : Matrix ι ι F} :
    InOrd blk (1 + x) ↔ InOrd blk x := by
  refine ⟨fun h => ?_, fun h => inOrd_one.add h⟩
  have h' := h.add (inOrd_one (blk := blk) (F := F)).neg
  rwa [add_neg_cancel_comm] at h'

/-- Finite sums of elements of the order lie in the order. -/
theorem inOrd_sum {α : Type*} (s : Finset α) {x : α → Matrix ι ι F}
    (h : ∀ i ∈ s, InOrd blk (x i)) : InOrd blk (∑ i ∈ s, x i) :=
  Finset.sum_induction x (InOrd blk) (fun _ _ ha hb => ha.add hb) inRad_zero.inOrd h

variable [Fintype ι] [DecidableEq ι]

/-- Powers of an element of the order lie in the order. -/
theorem inOrd_pow {x : Matrix ι ι F} (hx : InOrd blk x) (k : ℕ) : InOrd blk (x ^ k) := by
  induction k with
  | zero => simpa using (inOrd_one : InOrd blk (1 : Matrix ι ι F))
  | succ k ih => rw [pow_succ]; exact InOrd.mul ih hx

/-- A polynomial with integral coefficients evaluated at an element of the order lies in the
order. -/
theorem inOrd_aeval {x : Matrix ι ι F} (hx : InOrd blk x) {P : Polynomial F}
    (hP : ∀ k, valuation F (P.coeff k) ≤ 1) : InOrd blk (Polynomial.aeval x P) := by
  rw [Polynomial.aeval_eq_sum_range]
  exact inOrd_sum _ fun k _ => inOrd_smul (hP k) (inOrd_pow hx k)

/-- The characteristic polynomial of a matrix with integral entries has integral
coefficients. -/
theorem val_charpoly_coeff_le_one {x : Matrix ι ι F} (hx : ∀ p q, valuation F (x p q) ≤ 1)
    (k : ℕ) : valuation F (x.charpoly.coeff k) ≤ 1 := by
  let y : Matrix ι ι 𝒪[F] := fun p q => ⟨x p q, hx p q⟩
  have hy : y.map (𝒪[F]).subtype = x := Matrix.ext fun _ _ => rfl
  rw [← hy, Matrix.charpoly_map, Polynomial.coeff_map]
  exact (y.charpoly.coeff k).2

/-- **Inverses in the order.** If `x` lies in the block-triangular order and `det x` is a unit,
then `x⁻¹` lies in the order: by Cayley–Hamilton, `x⁻¹` is a polynomial in `x` with integral
coefficients divided by `± det x`. -/
theorem inOrd_inv {x : Matrix ι ι F} (hx : InOrd blk x) (hdet : valuation F x.det = 1) :
    InOrd blk x⁻¹ := by
  set P := x.charpoly with hPdef
  set c := P.coeff 0 with hcdef
  have hc : valuation F c = 1 := by
    have h := Matrix.det_eq_sign_charpoly_coeff x
    rw [← hPdef, ← hcdef] at h
    rw [h, map_mul, map_pow, Valuation.map_neg, Valuation.map_one, one_pow, one_mul] at hdet
    exact hdet
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hc
    exact zero_ne_one hc
  have h0 : Polynomial.aeval x P = 0 := Matrix.aeval_self_charpoly x
  rw [← Polynomial.X_mul_divX_add P, map_add, map_mul, Polynomial.aeval_X,
    Polynomial.aeval_C, ← hcdef] at h0
  set A := Polynomial.aeval x P.divX
  have hxA : x * ((-c⁻¹) • A) = 1 := by
    rw [Matrix.mul_smul, eq_neg_of_add_eq_zero_left h0, smul_neg, neg_smul, neg_neg,
      Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  rw [Matrix.inv_eq_right_inv hxA]
  refine inOrd_smul ?_ (inOrd_aeval hx fun k => ?_)
  · rw [Valuation.map_neg, map_inv₀, hc, inv_one]
  · rw [Polynomial.coeff_divX]
    exact val_charpoly_coeff_le_one (fun p q => (hx p q).1) (k + 1)

/-- An invertible matrix whose determinant is a unit lies in `J0 blk` exactly when it lies in
the block-triangular order. -/
theorem mem_J0_iff_inOrd (g : GL ι F) (hdet : valuation F (g : Matrix ι ι F).det = 1) :
    g ∈ J0 F blk ↔ InOrd blk (g : Matrix ι ι F) := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rw [Matrix.coe_units_inv]
  exact inOrd_inv h hdet

/-- An element `η ≡ 1` modulo the maximal ideal has valuation one. -/
theorem val_eq_one_of_val_sub_one_lt_one {η : F} (hη : valuation F (η - 1) < 1) :
    valuation F η = 1 := by
  have h := Valuation.map_one_add_of_lt (valuation F) hη
  rwa [add_sub_cancel] at h

/-- An element `η ≡ 1` modulo the maximal ideal is nonzero. -/
theorem ne_zero_of_val_sub_one_lt_one {η : F} (hη : valuation F (η - 1) < 1) : η ≠ 0 := by
  intro h0
  rw [h0, zero_sub, Valuation.map_neg, Valuation.map_one] at hη
  exact lt_irrefl _ hη

/-- **The pointwise identity.** If `z = η (1 + y)` with `η ≡ 1` modulo the maximal ideal and
`det z` a unit, then `z ∈ J0 blk` exactly when `y` lies in the block-triangular order. -/
theorem mem_J0_iff_inOrd_of_eq_smul {η : F} (hη : valuation F (η - 1) < 1) {z y : GL ι F}
    (hzy : (z : Matrix ι ι F) = η • (1 + (y : Matrix ι ι F)))
    (hdet : valuation F (z : Matrix ι ι F).det = 1) :
    z ∈ J0 F blk ↔ InOrd blk (y : Matrix ι ι F) := by
  rw [mem_J0_iff_inOrd z hdet, hzy, inOrd_smul_iff (val_eq_one_of_val_sub_one_lt_one hη),
    inOrd_one_add_iff]

end Order

section Conjugation

variable {F : Type u} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The valuation of the determinant is a conjugation invariant. -/
theorem val_det_conj [ValuativeRel F] (x y : GL ι F) :
    valuation F ((x⁻¹ * y * x : GL ι F) : Matrix ι ι F).det =
      valuation F (y : Matrix ι ι F).det := by
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc,
    ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, one_mul]

/-- Conjugates of an element whose determinant is a unit have unit determinant. -/
theorem val_det_conj_of_val_det [ValuativeRel F] (x : GL ι F) {y : GL ι F}
    (hy : valuation F (y : Matrix ι ι F).det = 1) :
    valuation F ((x⁻¹ * y * x : GL ι F) : Matrix ι ι F).det = 1 := by
  rw [val_det_conj, hy]

/-- Conjugation commutes with `y ↦ η (1 + y)`. -/
theorem coe_conj_of_eq_smul {η : F} {γ γ'' : GL ι F}
    (h : (γ : Matrix ι ι F) = η • (1 + (γ'' : Matrix ι ι F))) (x : GL ι F) :
    ((x⁻¹ * γ * x : GL ι F) : Matrix ι ι F) =
      η • (1 + ((x⁻¹ * γ'' * x : GL ι F) : Matrix ι ι F)) := by
  have hx : ((x⁻¹ : GL ι F) : Matrix ι ι F) * (x : Matrix ι ι F) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  simp only [Units.val_mul, h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_one, hx]

/-- If `γ = η (1 + γ'')` with `η ≠ 0`, then `γ` and `γ''` have the same centralizer. -/
theorem twistedCentralizer_eq_of_eq_smul {η : F} (hη : η ≠ 0) {γ γ'' : GL ι F}
    (h : (γ : Matrix ι ι F) = η • (1 + (γ'' : Matrix ι ι F))) :
    twistedCentralizer (MonoidHom.id (GL ι F)) γ =
      twistedCentralizer (MonoidHom.id (GL ι F)) γ'' := by
  ext x
  rw [mem_twistedCentralizer, mem_twistedCentralizer]
  change x⁻¹ * γ * x = γ ↔ x⁻¹ * γ'' * x = γ''
  constructor
  · intro hx
    apply Units.ext
    have h1 : ((x⁻¹ * γ * x : GL ι F) : Matrix ι ι F) = (γ : Matrix ι ι F) := by rw [hx]
    rw [coe_conj_of_eq_smul h x, h] at h1
    exact add_left_cancel (smul_right_injective _ hη h1)
  · intro hx
    apply Units.ext
    rw [coe_conj_of_eq_smul h x, hx, h]

end Conjugation

section Orbital

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- If `γ` and `γ''` have the same centralizer and `φ(x⁻¹ γ x) = φ''(x⁻¹ γ'' x)` for every `x`,
the weighted orbital integral of `φ` at `γ` equals the weighted orbital integral of `φ''` at `γ''`
for the transported quotient measure. -/
theorem weightedOrbitalIntegral_eq_of_centralizer_eq (ω : G →* Circle) {γ γ'' : G}
    (h : twistedCentralizer (MonoidHom.id G) γ = twistedCentralizer (MonoidHom.id G) γ'')
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id G) γ, ω c = 1)
    (hω'' : ∀ c ∈ twistedCentralizer (MonoidHom.id G) γ'', ω c = 1)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) γ))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) γ))]
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) γ''))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) γ''))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) γ))) (φ φ'' : G → ℂ)
    (hφ : ∀ x : G, φ (x⁻¹ * γ * x) = φ'' (x⁻¹ * γ'' * x)) :
    weightedOrbitalIntegral ω γ'' hω'' (Measure.map (leftQuotientEquivOfEq h) ν) φ'' =
      weightedOrbitalIntegral ω γ hω ν φ := by
  let e := (leftQuotientEquivOfEq h).toMeasurableEquiv
  change (∫ q, weightedOrbitFunction ω γ'' hω'' φ'' q ∂Measure.map e ν) = _
  rw [integral_map_equiv e, weightedOrbitalIntegral]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h x =>
    change (ω x : ℂ) * φ'' (x⁻¹ * γ'' * x) = (ω x : ℂ) * φ (x⁻¹ * γ * x)
    rw [hφ x]

end Orbital

section Main

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] {n : ℕ} (blk : Fin n → ℕ)

open Classical in
/-- **Waldspurger VII 5, equality (3).** Let `γ = η (1 + γ'')` in `GL_n(F)` with
`η ≡ 1` modulo the maximal ideal of `F` and `det γ` a unit, and let `t` be the valuation of
`det γ''`. For every character `ω` trivial on the common centralizer, every measure `ν` on the
quotient by the centralizer of `γ` and every constant `c`, the `ω`-weighted orbital integral at
`γ` of `c · 1_{J0 blk}` equals the `ω`-weighted orbital integral at `γ''`, for the transported
measure, of `c` times the indicator of the invertible elements of the block-triangular order
whose determinant has valuation `t`. -/
theorem weightedOrbitalIntegral_parahoric_eq {η : F} (hη : valuation F (η - 1) < 1)
    {γ γ'' : GL (Fin n) F} (hγ : (γ : Matrix (Fin n) (Fin n) F) =
      η • (1 + (γ'' : Matrix (Fin n) (Fin n) F)))
    (hdet : valuation F (γ : Matrix (Fin n) (Fin n) F).det = 1)
    (ω : GL (Fin n) F →* Circle)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id (GL (Fin n) F)) γ, ω c = 1)
    (hω'' : ∀ c ∈ twistedCentralizer (MonoidHom.id (GL (Fin n) F)) γ'', ω c = 1)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id (GL (Fin n) F)) γ))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id (GL (Fin n) F)) γ))]
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id (GL (Fin n) F)) γ''))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id (GL (Fin n) F)) γ''))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id (GL (Fin n) F)) γ))) (c : ℂ) :
    weightedOrbitalIntegral ω γ'' hω''
        (Measure.map (leftQuotientEquivOfEq
          (twistedCentralizer_eq_of_eq_smul (ne_zero_of_val_sub_one_lt_one hη) hγ)) ν)
        (fun x => c * if valuation F (x : Matrix (Fin n) (Fin n) F).det =
            valuation F (γ'' : Matrix (Fin n) (Fin n) F).det ∧
            InOrd blk (x : Matrix (Fin n) (Fin n) F) then 1 else 0) =
      weightedOrbitalIntegral ω γ hω ν (fun x => c * if x ∈ J0 F blk then 1 else 0) := by
  apply weightedOrbitalIntegral_eq_of_centralizer_eq
  intro x
  have hconj := coe_conj_of_eq_smul hγ x
  rw [mem_J0_iff_inOrd_of_eq_smul hη hconj (val_det_conj_of_val_det x hdet),
    if_congr (and_iff_right (val_det_conj x γ'')) rfl rfl]

end Main

end CyclicInductionLieParahoricShift

open CyclicInductionLieParahoricShift

open Classical in
/-- **Waldspurger VII 5, equality (3).** Let `F` be a field with a valuation, `blk` a block
function on `Fin n`, `J0 F blk` the units of the block-triangular order `{x | InOrd blk x}` of
`M_n(F)`, and `γ = η (1 + γ'')` in `GL_n(F)` with `η ∈ F`, `η ≡ 1` modulo the maximal ideal, and
`det γ` a unit. Then `γ` and `γ''` have the same centralizer, for every `x ∈ GL_n(F)` the
conjugate `x⁻¹ γ x` lies in `J0 F blk` exactly when `x⁻¹ γ'' x` lies in the order (its
determinant having the valuation of `det γ''`), and for every character `ω` of `GL_n(F)` trivial
on the common centralizer, every measure `ν` on the quotient of `GL_n(F)` by the centralizer of
`γ` and every `c ∈ ℂ`: the `ω`-weighted orbital integral at `γ''`, for the transported measure, of
`c` times the indicator of `{x | v(det x) = v(det γ'') ∧ InOrd blk x}` equals the `ω`-weighted
orbital integral at `γ` of `c · 1_{J0 F blk}`. -/
def CyclicInductionLieParahoricShiftStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] (n : ℕ) (blk : Fin n → ℕ)
    (η : F), valuation F (η - 1) < 1 →
    ∀ γ γ'' : GL (Fin n) F,
    (γ : Matrix (Fin n) (Fin n) F) = η • (1 + (γ'' : Matrix (Fin n) (Fin n) F)) →
    valuation F (γ : Matrix (Fin n) (Fin n) F).det = 1 →
    ∃ h : twistedCentralizer (MonoidHom.id (GL (Fin n) F)) γ =
        twistedCentralizer (MonoidHom.id (GL (Fin n) F)) γ'',
      (∀ x : GL (Fin n) F, x⁻¹ * γ * x ∈ J0 F blk ↔
        (valuation F ((x⁻¹ * γ'' * x : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det =
            valuation F (γ'' : Matrix (Fin n) (Fin n) F).det ∧
          InOrd blk ((x⁻¹ * γ'' * x : GL (Fin n) F) : Matrix (Fin n) (Fin n) F))) ∧
      ∀ (ω : GL (Fin n) F →* Circle)
        (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id (GL (Fin n) F)) γ, ω c = 1)
        (hω'' : ∀ c ∈ twistedCentralizer (MonoidHom.id (GL (Fin n) F)) γ'', ω c = 1)
        [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id (GL (Fin n) F)) γ))]
        [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id (GL (Fin n) F)) γ))]
        [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id (GL (Fin n) F)) γ''))]
        [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id (GL (Fin n) F)) γ''))]
        (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id (GL (Fin n) F)) γ)))
        (c : ℂ),
        weightedOrbitalIntegral ω γ'' hω'' (Measure.map (leftQuotientEquivOfEq h) ν)
            (fun x => c * if valuation F (x : Matrix (Fin n) (Fin n) F).det =
                valuation F (γ'' : Matrix (Fin n) (Fin n) F).det ∧
                InOrd blk (x : Matrix (Fin n) (Fin n) F) then 1 else 0) =
          weightedOrbitalIntegral ω γ hω ν (fun x => c * if x ∈ J0 F blk then 1 else 0)

/-- Proof of `CyclicInductionLieParahoricShiftStatement`. -/
theorem cyclicInductionLieParahoricShift : CyclicInductionLieParahoricShiftStatement.{u} := by
  intro F _ _ _ n blk η hη γ γ'' hγ hdet
  refine ⟨twistedCentralizer_eq_of_eq_smul (ne_zero_of_val_sub_one_lt_one hη) hγ,
    fun x => ?_, fun ω hω hω'' _ _ _ _ ν c =>
      weightedOrbitalIntegral_parahoric_eq blk hη hγ hdet ω hω hω'' ν c⟩
  rw [mem_J0_iff_inOrd_of_eq_smul hη (coe_conj_of_eq_smul hγ x)
    (val_det_conj_of_val_det x hdet), and_iff_right (val_det_conj x γ'')]

end Langlands.BaseChange
