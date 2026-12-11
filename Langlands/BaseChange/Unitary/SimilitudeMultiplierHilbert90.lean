import Langlands.BaseChange.Unitary.SimilitudeScalarValuation
import Langlands.BaseChange.CyclicAlgebraHilbert90

/-! # Hilbert's Theorem 90 for the multipliers of unramified unitary similitudes

For an unramified similitude datum over `F` with cyclic scalar algebra `L`, a multiplier
`t ∈ Lˣ` of the upper similitude group of norm one to `F` is `σ(a) / a` for a multiplier
`a` of the same group. When `n` is odd the multipliers are the scalars `t` with
`t = m · m̄`, and the plain Hilbert 90 solution `y` of `σ(y) / y = t` may fail to be of this
form. The set of fixed coefficient factors where the scalar `y` is locally a norm is
recorded by an idempotent `E`. Since the generator of the cyclic action multiplies `y` by
the norm `t`, it fixes `E`. Being fixed by the conjugation and by the generator, `E` is the
scalar of an idempotent of `F`, so `E = 1` (and `a = y`) or `E = 0`. In the second case every
factor is fixed and `y` has odd order at each of them, and `a = y · ϖ` for a uniformizer
`ϖ` of `F`, because `ϖ` keeps order one at every factor. -/

noncomputable section

set_option autoImplicit false

open Langlands.ClassFieldTheory.Local
open scoped WithZero

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

namespace SimilitudeModel

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{u, v} S n)

theorem coefficientConjugation_involutive (y : C.M) :
    C.unitary.coefficientConjugation (C.unitary.coefficientConjugation y) = y :=
  funext (C.unitary.c_involutive y)

/-- After multiplication by `e`, the coefficient `x` agrees with a coefficient norm. -/
def IsNormOn (e x : C.M) : Prop :=
  ∃ m : C.Mˣ, e * ((m : C.M) * C.unitary.coefficientConjugation m) = e * x

open Classical in
/-- The idempotent supported on the factors where `x` is locally a norm: every exchanged
factor, and the fixed factors `w` where `x_w = y · c(y)`. -/
def normSupport (x : C.M) : C.M := fun w =>
  if ∀ h : C.unitary.bar w = w,
      ∃ y : C.unitary.B w, y * C.unitary.fixedConj w h y = x w then 1 else 0

theorem normSupport_apply_eq_zero_or_one (x : C.M) (w : C.unitary.W) :
    C.normSupport x w = 0 ∨ C.normSupport x w = 1 := by
  unfold normSupport
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem isIdempotentElem_normSupport (x : C.M) : IsIdempotentElem (C.normSupport x) := by
  funext w
  change C.normSupport x w * C.normSupport x w = C.normSupport x w
  rcases C.normSupport_apply_eq_zero_or_one x w with h | h <;> rw [h] <;> simp

private theorem normSupport_apply_of_not_fixed (x : C.M) (w : C.unitary.W)
    (h : C.unitary.bar w ≠ w) : C.normSupport x w = 1 := by
  unfold normSupport
  rw [ite_eq_left]
  exact fun h' => absurd h' h

private theorem normSupport_apply_of_fixed (x : C.M) (w : C.unitary.W)
    (h : C.unitary.bar w = w) :
    C.normSupport x w = 1 ↔ ∃ y : C.unitary.B w, y * C.unitary.fixedConj w h y = x w := by
  unfold normSupport
  split_ifs with hc
  · exact ⟨fun _ => hc h, fun _ => rfl⟩
  · refine ⟨fun h0 => absurd h0 zero_ne_one, fun hy => absurd (fun _ => hy) hc⟩

theorem coefficientConjugation_normSupport (x : C.M) :
    C.unitary.coefficientConjugation (C.normSupport x) = C.normSupport x := by
  funext w
  by_cases h : C.unitary.bar w = w
  · rw [C.unitary.coefficientConjugation_apply_of_fixed _ w h]
    rcases C.normSupport_apply_eq_zero_or_one x w with h0 | h1
    · rw [h0, map_zero]
    · rw [h1, map_one]
  · have hb : C.unitary.bar (C.unitary.bar w) ≠ C.unitary.bar w := by
      rw [C.unitary.bar_involutive w]
      exact Ne.symm h
    change C.unitary.c w (C.normSupport x (C.unitary.bar w)) = C.normSupport x w
    rw [C.normSupport_apply_of_not_fixed x _ hb, C.normSupport_apply_of_not_fixed x w h, map_one]

/-- A conjugation-invariant unit is a coefficient norm on its norm support. -/
theorem isNormOn_normSupport (x : C.Mˣ)
    (hx : C.unitary.coefficientConjugation (x : C.M) = x) :
    C.IsNormOn (C.normSupport x) x := by
  classical
  let _ : LinearOrder C.unitary.W :=
    LinearOrder.lift' (Finite.equivFin C.unitary.W) (Finite.equivFin C.unitary.W).injective
  have hxw (w : C.unitary.W) : (x : C.M) w ≠ 0 :=
    (x.isUnit.map (Pi.evalRingHom C.unitary.B w)).ne_zero
  have hy0 (w : C.unitary.W) (h : C.unitary.bar w = w)
      (hy : ∃ y : C.unitary.B w, y * C.unitary.fixedConj w h y = (x : C.M) w) :
      hy.choose ≠ 0 := fun h0 => by
    have := hy.choose_spec
    rw [h0, zero_mul] at this
    exact hxw w this.symm
  let e : ∀ w, (C.unitary.B w)ˣ := fun w =>
    if h : C.unitary.bar w = w then
      (if hy : ∃ y : C.unitary.B w, y * C.unitary.fixedConj w h y = (x : C.M) w then
        Units.mk0 hy.choose (hy0 w h hy) else 1)
    else if w < C.unitary.bar w then Units.mk0 ((x : C.M) w) (hxw w) else 1
  refine ⟨MulEquiv.piUnits.symm e, ?_⟩
  have he : ∀ w, ((MulEquiv.piUnits.symm e : C.Mˣ) : C.M) w = (e w : C.unitary.B w) :=
    fun _ => rfl
  funext w
  change C.normSupport x w * (((MulEquiv.piUnits.symm e : C.Mˣ) : C.M) w *
      C.unitary.coefficientConjugation ((MulEquiv.piUnits.symm e : C.Mˣ) : C.M) w) =
    C.normSupport x w * (x : C.M) w
  by_cases h : C.unitary.bar w = w
  · rw [C.unitary.coefficientConjugation_apply_of_fixed _ w h, he]
    by_cases hy : ∃ y : C.unitary.B w, y * C.unitary.fixedConj w h y = (x : C.M) w
    · congr 1
      simp only [e, dite_eq_left h, dite_eq_left hy, Units.val_mk0]
      exact hy.choose_spec
    · have h0 : C.normSupport x w = 0 :=
        (C.normSupport_apply_eq_zero_or_one x w).resolve_right
          fun h1 => hy ((C.normSupport_apply_of_fixed x w h).1 h1)
      rw [h0, zero_mul, zero_mul]
  · congr 1
    have hbb : C.unitary.bar (C.unitary.bar w) = w := C.unitary.bar_involutive w
    have h' : ¬ C.unitary.bar (C.unitary.bar w) = C.unitary.bar w := by
      rw [hbb]
      exact Ne.symm h
    change (e w : C.unitary.B w) * C.unitary.c w (e (C.unitary.bar w)) = (x : C.M) w
    by_cases hw : w < C.unitary.bar w
    · have h1 : ¬ C.unitary.bar w < C.unitary.bar (C.unitary.bar w) := by
        rw [hbb]
        exact lt_asymm hw
      simp only [e, dite_eq_right h, dite_eq_right h', ite_eq_left hw, ite_eq_right h1,
        Units.val_one, map_one, mul_one, Units.val_mk0]
    · have h1 : C.unitary.bar w < C.unitary.bar (C.unitary.bar w) := by
        rw [hbb]
        exact lt_of_le_of_ne (not_lt.mp hw) h
      simp only [e, dite_eq_right h, dite_eq_right h', ite_eq_right hw, ite_eq_left h1,
        Units.val_one, one_mul, Units.val_mk0]
      exact congrFun hx w

/-- An idempotent on which `x` is a coefficient norm lies below the norm support. -/
theorem mul_normSupport_of_isNormOn (e x : C.M) (he : IsIdempotentElem e)
    (h : C.IsNormOn e x) : e * C.normSupport x = e := by
  obtain ⟨m, hm⟩ := h
  funext w
  have hew : e w = 0 ∨ e w = 1 := IsIdempotentElem.iff_eq_zero_or_one.mp (congrFun he w)
  change e w * C.normSupport x w = e w
  rcases hew with h0 | h1
  · rw [h0, zero_mul]
  · rw [h1, one_mul]
    by_cases hfix : C.unitary.bar w = w
    · refine (C.normSupport_apply_of_fixed x w hfix).2 ⟨(m : C.M) w, ?_⟩
      have hmw := congrFun hm w
      change e w * ((m : C.M) w * C.unitary.coefficientConjugation (m : C.M) w) =
        e w * x w at hmw
      rw [h1, one_mul, one_mul, C.unitary.coefficientConjugation_apply_of_fixed _ w hfix]
        at hmw
      exact hmw
    · exact C.normSupport_apply_of_not_fixed x w hfix

/-- A ring automorphism commuting with the conjugation transports local norms. -/
theorem isNormOn_map (ρ : C.M ≃+* C.M)
    (hρ : ∀ y, ρ (C.unitary.coefficientConjugation y) = C.unitary.coefficientConjugation (ρ y))
    {e x : C.M} (h : C.IsNormOn e x) : C.IsNormOn (ρ e) (ρ x) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨Units.map ρ.toMonoidHom m, ?_⟩
  change ρ e * (ρ m * C.unitary.coefficientConjugation (ρ m)) = ρ e * ρ x
  rw [← hρ, ← map_mul, ← map_mul, hm, map_mul]

/-- A ring automorphism commuting with the conjugation transports the norm support. -/
theorem normSupport_map (ρ : C.M ≃+* C.M)
    (hρ : ∀ y, ρ (C.unitary.coefficientConjugation y) = C.unitary.coefficientConjugation (ρ y))
    (x : C.Mˣ) (hx : C.unitary.coefficientConjugation (x : C.M) = x) :
    ρ (C.normSupport x) = C.normSupport (ρ x) := by
  have hρ' (y : C.M) : ρ.symm (C.unitary.coefficientConjugation y) =
      C.unitary.coefficientConjugation (ρ.symm y) := by
    apply ρ.injective
    rw [RingEquiv.apply_symm_apply, hρ, RingEquiv.apply_symm_apply]
  let x' : C.Mˣ := Units.map ρ.toMonoidHom x
  have hx' : C.unitary.coefficientConjugation (x' : C.M) = x' := by
    change C.unitary.coefficientConjugation (ρ x) = ρ x
    rw [← hρ, hx]
  have h1 := C.mul_normSupport_of_isNormOn _ _ ((C.isIdempotentElem_normSupport x).map ρ)
    (C.isNormOn_map ρ hρ (C.isNormOn_normSupport x hx))
  have h2 := C.mul_normSupport_of_isNormOn _ _
    ((C.isIdempotentElem_normSupport x').map ρ.symm)
    (C.isNormOn_map ρ.symm hρ' (C.isNormOn_normSupport x' hx'))
  change ρ.symm (C.normSupport (ρ x)) * C.normSupport (ρ.symm (ρ x)) =
    ρ.symm (C.normSupport (ρ x)) at h2
  rw [RingEquiv.symm_apply_apply] at h2
  have h3 := congrArg ρ h2
  rw [map_mul, RingEquiv.apply_symm_apply] at h3
  calc ρ (C.normSupport x) = ρ (C.normSupport x) * C.normSupport (ρ x) := h1.symm
    _ = C.normSupport (ρ x) * ρ (C.normSupport x) := mul_comm _ _
    _ = C.normSupport (ρ x) := h3

/-- Multiplying by a coefficient norm does not change the norm support. -/
theorem normSupport_norm_mul (x m : C.Mˣ)
    (hx : C.unitary.coefficientConjugation (x : C.M) = x) :
    C.normSupport ((m : C.M) * C.unitary.coefficientConjugation m * x) = C.normSupport x := by
  let N : C.Mˣ := m * Units.map C.unitary.coefficientConjugation.toMonoidHom m
  have hN : (N : C.M) = (m : C.M) * C.unitary.coefficientConjugation m := rfl
  have hNc : C.unitary.coefficientConjugation (N : C.M) = N := by
    rw [hN, map_mul, mul_comm, coefficientConjugation_involutive]
  have hy : C.unitary.coefficientConjugation ((N * x : C.Mˣ) : C.M) = (N * x : C.Mˣ) := by
    rw [Units.val_mul, map_mul, hNc, hx]
  have hstep (y : C.Mˣ) (n : C.Mˣ) (e : C.M) (h : C.IsNormOn e y) :
      C.IsNormOn e ((n : C.M) * C.unitary.coefficientConjugation n * y) := by
    obtain ⟨k, hk⟩ := h
    refine ⟨n * k, ?_⟩
    rw [Units.val_mul, map_mul]
    calc e * ((n : C.M) * k * (C.unitary.coefficientConjugation n *
          C.unitary.coefficientConjugation k)) =
        (n : C.M) * C.unitary.coefficientConjugation n *
          (e * ((k : C.M) * C.unitary.coefficientConjugation k)) := by ring
      _ = (n : C.M) * C.unitary.coefficientConjugation n * (e * y) := by rw [hk]
      _ = e * ((n : C.M) * C.unitary.coefficientConjugation n * y) := by ring
  have hconj_inv : C.unitary.coefficientConjugation ((m⁻¹ : C.Mˣ) : C.M) *
      C.unitary.coefficientConjugation (m : C.M) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have h1 := C.mul_normSupport_of_isNormOn _ _ (C.isIdempotentElem_normSupport x)
    (hstep x m _ (C.isNormOn_normSupport x hx))
  have h2 := C.mul_normSupport_of_isNormOn _ _ (C.isIdempotentElem_normSupport (N * x))
    (hstep (N * x) m⁻¹ _ (C.isNormOn_normSupport (N * x) hy))
  have hback : ((m⁻¹ : C.Mˣ) : C.M) * C.unitary.coefficientConjugation ((m⁻¹ : C.Mˣ) : C.M) *
      ((N * x : C.Mˣ) : C.M) = x := by
    rw [Units.val_mul, hN]
    calc ((m⁻¹ : C.Mˣ) : C.M) * C.unitary.coefficientConjugation ((m⁻¹ : C.Mˣ) : C.M) *
          ((m : C.M) * C.unitary.coefficientConjugation (m : C.M) * x) =
        (((m⁻¹ : C.Mˣ) : C.M) * m) * (C.unitary.coefficientConjugation ((m⁻¹ : C.Mˣ) : C.M) *
          C.unitary.coefficientConjugation (m : C.M)) * x := by ring
      _ = x := by rw [Units.inv_mul, hconj_inv, one_mul, one_mul]
  rw [hback] at h2
  change C.normSupport ((N * x : C.Mˣ) : C.M) * C.normSupport x =
    C.normSupport ((N * x : C.Mˣ) : C.M) at h2
  calc C.normSupport ((m : C.M) * C.unitary.coefficientConjugation m * x) =
      C.normSupport ((N * x : C.Mˣ) : C.M) := rfl
    _ = C.normSupport ((N * x : C.Mˣ) : C.M) * C.normSupport x := h2.symm
    _ = C.normSupport x * C.normSupport ((N * x : C.Mˣ) : C.M) := mul_comm _ _
    _ = C.normSupport x := h1

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

private theorem ord_mul_of_ne_zero {B : Type*} [Field B] [TopologicalSpace B] [ValuativeRel B]
    [IsNonarchimedeanLocalField B] {x y : B} (hx : x ≠ 0) (hy : y ≠ 0) :
    (LocalFieldData.ofInstances B).ord (x * y) =
      (LocalFieldData.ofInstances B).ord x + (LocalFieldData.ofInstances B).ord y := by
  unfold LocalFieldData.ord
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy),
    neg_add]

private theorem algebraNorm_inv_eq_one (D : UnramifiedSimilitudeDatum F n)
    (t : D.extension.Lˣ) (hN : D.scalarNorm t = 1) :
    Algebra.norm F ((t⁻¹ : D.extension.Lˣ) : D.extension.L) = 1 := by
  have h := congrArg Units.val (map_inv D.scalarNorm t)
  rw [hN, inv_one, Units.val_one] at h
  exact h

/-- Hilbert's Theorem 90 for the norm image: a multiplier `t` of the upper similitude group
of norm one to `F` is `σ(a) / a` for a multiplier `a` of the same group. -/
theorem exists_normImage_coboundary_eq (D : UnramifiedSimilitudeDatum F n)
    (t : D.extension.Lˣ) (ht : t ∈ D.upper.normImage) (hN : D.scalarNorm t = 1) :
    ∃ a ∈ D.upper.normImage, Units.map D.generator.toRingEquiv.toMonoidHom a / a = t := by
  classical
  let C := D.upper
  let σ' : D.extension.L →* D.extension.L := D.generator.toRingEquiv.toMonoidHom
  obtain ⟨y, hy⟩ :=
    D.cyclic.exists_unit_div_sigma_eq_of_algebraNorm_eq_one t⁻¹ (algebraNorm_inv_eq_one D t hN)
  have hy' : y / Units.map σ' y = t⁻¹ := hy
  have hσy : Units.map σ' y / y = t := by rw [← inv_div, hy', inv_inv]
  have hσy' : Units.map σ' y = t * y := by rw [← hσy, div_mul_cancel]
  -- The scalar `x` of `y` is multiplied by the norm `t` under the generator.
  let x : C.Mˣ := Units.map C.scalar.toMonoidHom y
  have hx : C.unitary.coefficientConjugation (x : C.M) = x := C.coefficientConjugation_scalar _
  obtain ⟨m, hm⟩ := (C.mem_normImage_iff t).1 ht
  have hρx : D.coefficientAction (x : C.M) =
      (m : C.M) * C.unitary.coefficientConjugation m * x := by
    change D.coefficientAction (C.scalar y) = _
    rw [D.coefficientAction_scalar, hm]
    change C.scalar ((Units.map σ' y : D.extension.Lˣ) : D.extension.L) = C.scalar t * C.scalar y
    rw [hσy', Units.val_mul, map_mul]
  -- The norm support of `x` is fixed by the generator and by the conjugation.
  let E := C.normSupport x
  have hE : D.coefficientAction E = E := by
    change D.coefficientAction (C.normSupport x) = C.normSupport x
    rw [C.normSupport_map D.coefficientAction D.coefficientAction_conj x hx, hρx,
      C.normSupport_norm_mul x m hx]
  obtain ⟨z, hz⟩ := (C.fixedCoefficients E).1 (C.coefficientConjugation_normSupport x)
  have hσz : D.generator z = z := C.scalar_closedEmbedding.injective (by
    rw [← D.coefficientAction_scalar, hz, hE])
  obtain ⟨f, hf⟩ := D.cyclic.2.2.2.2 z hσz
  have : Nontrivial D.extension.L := by
    obtain ⟨i⟩ := D.extension.nonempty
    exact Pi.nontrivial_at i
  have hinj : Function.Injective (C.scalar.comp (algebraMap F D.extension.L)) :=
    C.scalar_closedEmbedding.injective.comp (algebraMap F D.extension.L).injective
  have hEf : E = C.scalar (algebraMap F D.extension.L f) := by rw [hf, hz]
  have hff : f * f = f := hinj (by
    rw [RingHom.comp_apply, RingHom.comp_apply, map_mul, map_mul, ← hEf]
    exact C.isIdempotentElem_normSupport x)
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hff with h0 | h1
  · -- `E = 0`: every factor is fixed and `y` has odd order there; multiply by `ϖ`.
    have hE0 : E = 0 := by rw [hEf, h0, map_zero, map_zero]
    let ϖ : Fˣ := localUniformizer F
    let p : D.extension.Lˣ := Units.map (algebraMap F D.extension.L).toMonoidHom ϖ
    have hϖ : (LocalFieldData.ofInstances F).discreteValuation (ϖ : F) = WithZero.exp (-1) := by
      have h := discreteLocalValuation_of_unit F (localUniformizer F)
      rw [normalizedUnitOrder_localUniformizer] at h
      exact h
    refine ⟨y * p, (C.mem_normImage_iff_forall_fixed _).2 fun w h => ?_, ?_⟩
    · let cw := C.unitary.fixedConj w h
      have hc := C.unitary.continuous_fixedConj w h
      have hc' := C.unitary.continuous_fixedConj_symm w h
      have hu : IsUnramifiedQuadratic (LocalFieldData.ofInstances (C.unitary.B w)) cw :=
        C.unitary.unramified w h
      let xw : C.unitary.B w := C.scalar y w
      let pw : C.unitary.B w := C.scalar p w
      have hxw0 : xw ≠ 0 := (x.isUnit.map (Pi.evalRingHom C.unitary.B w)).ne_zero
      have hpw0 : pw ≠ 0 :=
        ((Units.map C.scalar.toMonoidHom p).isUnit.map (Pi.evalRingHom C.unitary.B w)).ne_zero
      have hnot : ¬ ∃ y' : C.unitary.B w, y' * cw y' = xw := fun hex => by
        have h1 := (C.normSupport_apply_of_fixed x w h).2 hex
        have h0 : C.normSupport x w = 0 := congrFun hE0 w
        rw [h1] at h0
        exact one_ne_zero h0
      have hodd : ¬ Even ((LocalFieldData.ofInstances (C.unitary.B w)).ord xw) := by
        rwa [← exists_mul_conj_eq_iff_even_ord cw hc hc' hu (C.fixedConj_scalar w h y) hxw0]
      have hpord : (LocalFieldData.ofInstances (C.unitary.B w)).ord pw = 1 := by
        unfold LocalFieldData.ord
        have h2 := C.discreteValuation_scalar_algebraMap w h (ϖ : F)
        change -WithZero.log ((C.unitary.localData w).discreteValuation
          (C.scalar (algebraMap F D.extension.L ϖ) w)) = 1
        rw [h2, hϖ, WithZero.log_exp, neg_neg]
      have hval : C.scalar ((y * p : D.extension.Lˣ) : D.extension.L) w = xw * pw := by
        rw [Units.val_mul, map_mul, Pi.mul_apply]
      have hfix : cw (xw * pw) = xw * pw := by
        rw [← hval]
        exact C.fixedConj_scalar w h _
      have heven : Even ((LocalFieldData.ofInstances (C.unitary.B w)).ord (xw * pw)) := by
        rw [ord_mul_of_ne_zero hxw0 hpw0, hpord]
        exact Int.not_even_iff_odd.mp hodd |>.add_one
      obtain ⟨y', hy'⟩ :=
        (exists_mul_conj_eq_iff_even_ord cw hc hc' hu hfix (mul_ne_zero hxw0 hpw0)).2 heven
      have hy'0 : y' ≠ 0 := by
        rintro rfl
        rw [zero_mul] at hy'
        exact mul_ne_zero hxw0 hpw0 hy'.symm
      exact ⟨Units.mk0 y' hy'0, by rw [Units.val_mk0, hval]; exact hy'⟩
    · have hp : Units.map σ' p = p := Units.ext (D.generator.commutes (ϖ : F))
      rw [map_mul, hp, mul_div_mul_right_eq_div, hσy]
  · -- `E = 1`: `y` is already a coefficient norm.
    have hE1 : E = 1 := by rw [hEf, h1, map_one, map_one]
    obtain ⟨m', hm'⟩ := C.isNormOn_normSupport x hx
    change E * _ = E * _ at hm'
    rw [hE1, one_mul, one_mul] at hm'
    exact ⟨y, (C.mem_normImage_iff y).2 ⟨m', hm'⟩, hσy⟩

/-- Hilbert's Theorem 90 for the multipliers: a multiplier `t` of the upper similitude group
of norm one to `F` is `σ(a) / a` for a multiplier `a` of the same group. For `n` even every
element of `Lˣ` is a multiplier; for `n` odd the multipliers form the norm image. -/
theorem exists_range_multiplier_coboundary_eq (D : UnramifiedSimilitudeDatum F n)
    (t : D.extension.Lˣ) (ht : t ∈ D.upper.multiplier.range) (hN : D.scalarNorm t = 1) :
    ∃ a ∈ D.upper.multiplier.range, Units.map D.generator.toRingEquiv.toMonoidHom a / a = t := by
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨y, hy⟩ :=
      D.cyclic.exists_unit_div_sigma_eq_of_algebraNorm_eq_one t⁻¹ (algebraNorm_inv_eq_one D t hN)
    refine ⟨y, by rw [D.upper.range_multiplier_eq_top_of_even hn]; exact Subgroup.mem_top _, ?_⟩
    have hy' : y / Units.map D.generator.toRingEquiv.toMonoidHom y = t⁻¹ := hy
    rw [← inv_div, hy', inv_inv]
  · rw [D.upper.range_multiplier_eq_normImage_of_odd hn] at ht ⊢
    exact D.exists_normImage_coboundary_eq t ht hN

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
