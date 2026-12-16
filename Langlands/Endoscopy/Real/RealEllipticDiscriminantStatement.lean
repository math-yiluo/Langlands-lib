import Langlands.Endoscopy.Real.RealEllipticDenominatorStatement

/-! # Twisted elliptic discriminants and the phase of the denominator -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticCohomology EllipticPlanes EllipticDenominator

namespace EllipticDiscriminant

variable {m : ℕ}

/-- The complex Lie algebra in split isotropic coordinates. -/
def skew (m : ℕ) : Submodule ℂ (Operators m) where
  carrier := {X | ∀ i j, entry X i j = -entry X j.swap i.swap}
  zero_mem' := by simp [entry]
  add_mem' := by
    intro X Y hX hY i j
    change entry X i j + entry Y i j = -(entry X j.swap i.swap + entry Y j.swap i.swap)
    rw [hX i j, hY i j, neg_add]
  smul_mem' := by
    intro c X hX i j
    change c * entry X i j = -(c * entry X j.swap i.swap)
    rw [hX i j, mul_neg]

/-- The diagonal Lie algebra of the torus. -/
def diagonal (m : ℕ) : Submodule ℂ (skew m) where
  carrier := {X | ∀ i j, i ≠ j → entry X.val i j = 0}
  zero_mem' := by simp [entry]
  add_mem' := by
    intro X Y hX hY i j hij
    change entry X.val i j + entry Y.val i j = 0
    rw [hX i j hij, hY i j hij, add_zero]
  smul_mem' := by
    intro c X hX i j hij
    change c * entry X.val i j = 0
    rw [hX i j hij, mul_zero]

/-- Preservation of both spaces needed to act on the quotient. -/
structure Stable (a : Points m) : Prop where
  lie : ∀ X ∈ skew m, adjoint a X ∈ skew m
  torus : diagonal m ≤ (diagonal m).comap ((adjoint a).restrict lie)

def quotientDet {V : Type} [AddCommGroup V] [Module ℂ V] (p : Submodule ℂ V)
    (f : Module.End ℂ V) (h : p ≤ p.comap f) : ℂ :=
  LinearMap.det (M := V ⧸ p) (LinearMap.id - p.mapQ p f h)

/-- The determinant before taking the square root of the absolute value. -/
def discriminant (a : Points m) (h : Stable a) : ℂ :=
  quotientDet (V := ↥(skew m)) (diagonal m) ((adjoint a).restrict h.lie) h.torus

abbrev Increasing (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}

/-- Two singleton orbits per pair of ordinary planes and one doubleton per ordinary plane. -/
abbrev Orbits (m : ℕ) := (Increasing m ⊕ Increasing m) ⊕ Fin m

/-- Products of the root values around each orbit in the lower triangular chamber. -/
def orbitValue (a : Points m) : Orbits m → ℂ
  | .inl (.inl p) => (a (some p.val.2) / a (some p.val.1)).val
  | .inl (.inr p) => ((a (some p.val.1) * a (some p.val.2))⁻¹).val
  | .inr i => ((a (some i))⁻¹).val ^ 2

theorem card_orbits (m : ℕ) : Fintype.card (Orbits m) = m ^ 2 := by
  let f : Orbits m → Fin m × Fin m := Sum.elim (Sum.elim Subtype.val (fun p => p.val.swap))
    (fun i => (i,i))
  have hf : Function.Bijective f := by
    constructor
    · rintro ((⟨⟨i,j⟩, h⟩ | ⟨⟨i,j⟩, h⟩) | i) ((⟨⟨k,l⟩, g⟩ | ⟨⟨k,l⟩, g⟩) | k) he <;>
        simp [f] at he ⊢ <;> grind
    · rintro ⟨i,j⟩
      rcases lt_trichotomy i j with h | rfl | h
      · exact ⟨.inl (.inl ⟨(i,j),h⟩), rfl⟩
      · exact ⟨.inr i, rfl⟩
      · exact ⟨.inl (.inr ⟨(j,i),h⟩), rfl⟩
  rw [Fintype.card_congr (Equiv.ofBijective f hf), Fintype.card_prod, Fintype.card_fin, sq]

variable {ι : Type*} [Fintype ι]

def denominator (z : ι → ℂ) := ∏ i, (1 - z i)

theorem denominator_orbitValue (a : Points m) : denominator (orbitValue a) = product a := by
  rw [denominator, Fintype.prod_sum_type, Fintype.prod_sum_type, product, Finset.prod_mul_distrib]
  rfl

/-- The complex sign, extended by zero at the origin. -/
def phase (z : ℂ) := z / (‖z‖ : ℂ)

/-- The individual group contribution with positive-root a-data `i` and negative-root
χ-data given by the complex sign. -/
def deltaII (z : ι → ℂ) := ∏ i, (phase ((z i - 1) / Complex.I))⁻¹

def deltaIV (d : ℂ) : ℂ := Real.sqrt ‖d‖

open Complex in
theorem phase_div_I (z : ℂ) : phase ((z - 1) / I) = I * (1 - z) / ↑‖1 - z‖ := by
  have h : (z - 1) / I = I * (1 - z) := by
    rw [div_eq_iff I_ne_zero, mul_right_comm, I_mul_I]
    ring
  rw [phase, h, norm_mul, norm_I, one_mul]

theorem deltaII_eq (z : ι → ℂ) :
    deltaII z = ((Complex.I ^ Fintype.card ι * denominator z) / ↑‖denominator z‖)⁻¹ := by
  simp only [deltaII, phase_div_I, Finset.prod_inv_distrib, Finset.prod_div_distrib,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, denominator,
    Complex.ofReal_prod, norm_prod]

theorem deltaIV_mul_star (z : ℂ) : deltaIV (z * star z) = (‖z‖ : ℂ) := by
  rw [deltaIV, norm_mul, norm_star, ← sq, Real.sqrt_sq (norm_nonneg _)]

theorem ratio (z : ι → ℂ) (hz : denominator z ≠ 0) :
    deltaIV (denominator z * star (denominator z)) / deltaII z =
      Complex.I ^ Fintype.card ι * denominator z := by
  rw [deltaIV_mul_star, deltaII_eq, div_inv_eq_mul, mul_div_cancel₀]
  exact_mod_cast norm_ne_zero_iff.mpr hz

/-- Only the ordinary planes need unitary multipliers. -/
def UnitaryOrdinary (a : Points m) : Prop :=
  ∀ i : Fin m, star (a (some i)) = (a (some i))⁻¹

theorem unitary_includeCircle (u : CompactElliptic m) : UnitaryOrdinary (includeCircle m u) := by
  intro i
  have hi := congrFun (sigma_includeCircle u) (some i)
  exact inv_eq_iff_eq_inv.mp hi

theorem orbitValue_inv {a : Points m} (ha : UnitaryOrdinary a) (i : Orbits m) :
    orbitValue a⁻¹ i = star (orbitValue a i) := by
  unfold UnitaryOrdinary at ha
  rcases i with (p|p)|i <;>
    simp only [orbitValue, Pi.inv_apply, ← Units.coe_star, star_div, star_inv, star_mul,
      star_pow, ha, inv_inv, mul_comm]

theorem product_inv {a : Points m} (ha : UnitaryOrdinary a) : product a⁻¹ = star (product a) := by
  rw [← denominator_orbitValue, ← denominator_orbitValue, denominator, denominator, star_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [star_sub, star_one, orbitValue_inv ha]

end EllipticDiscriminant

open EllipticDiscriminant

/-- Factorization of the determinant on the Lie algebra modulo the toral Lie algebra. -/
def RealEllipticDiscriminantStatement : Prop :=
  ∀ (m : ℕ) (a : Points m), ∃ h : Stable a, discriminant a h = product a * product a⁻¹

namespace RealEllipticDiscriminantStatement

variable (h : RealEllipticDiscriminantStatement) {m : ℕ} {a : Points m}

include h in
theorem factor (ha : UnitaryOrdinary a) (hr : Function.Injective (eigenvalues a)) :
    ∃ stable : Stable a,
      deltaIV (discriminant a stable) = (‖product a‖ : ℂ) ∧
      deltaIV (discriminant a stable) / deltaII (orbitValue a) = Complex.I ^ (m ^ 2) * product a := by
  obtain ⟨stable, he⟩ := h m a
  refine ⟨stable, ?_⟩
  rw [he, product_inv ha]
  refine ⟨deltaIV_mul_star _, ?_⟩
  have hn := product_ne_zero hr
  rw [← denominator_orbitValue] at hn ⊢
  rw [ratio _ hn, card_orbits]

/-- The epsilon factor for the virtual difference of pinned torus characters in split
ranks `m` and `dH`, using the convention with sign character epsilon factor `i`. -/
def epsilonPhase (m dH : ℕ) : ℂ := Complex.I ^ dH / Complex.I ^ m

theorem phase_sign {dH qG qH r : ℕ} (hG : 2 * qG = m + m ^ 2) (hH : 2 * qH = dH + r) :
    epsilonPhase m dH * (Complex.I ^ r / Complex.I ^ (m ^ 2)) =
      (-1 : ℂ) ^ qG / (-1 : ℂ) ^ qH := by
  rw [epsilonPhase, div_mul_div_comm, ← pow_add, ← pow_add, ← hH, ← hG, pow_mul, pow_mul,
    Complex.I_sq]
  rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow, inv_neg, inv_one, mul_comm]

include h in
/-- Comparison with a connected side specified by its chamber root values and dimensions. -/
theorem comparison {ι : Type*} [Fintype ι] (z : ι → ℂ) (hz : denominator z ≠ 0)
    {dH qG qH : ℕ} (hG : 2 * qG = m + m ^ 2) (hH : 2 * qH = dH + Fintype.card ι)
    (ha : UnitaryOrdinary a) (hr : Function.Injective (eigenvalues a)) :
    ∃ stable : Stable a,
      epsilonPhase m dH * ((deltaII (orbitValue a) / deltaII z) /
        (deltaIV (discriminant a stable) / deltaIV (denominator z * star (denominator z)))) =
      ((-1 : ℂ) ^ qG / (-1 : ℂ) ^ qH) * (denominator z / product a) := by
  obtain ⟨stable, _, hratio⟩ := h.factor ha hr
  refine ⟨stable, ?_⟩
  rw [div_div_div_comm, ← inv_div (deltaIV (discriminant a stable)),
    ← inv_div (deltaIV (denominator z * star (denominator z))), hratio, ratio z hz,
    inv_div_inv, mul_div_mul_comm, ← mul_assoc, phase_sign hG hH]

end RealEllipticDiscriminantStatement

end Langlands.Endoscopy.Real
