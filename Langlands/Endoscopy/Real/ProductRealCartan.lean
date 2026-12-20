import Langlands.Endoscopy.Real.ProductRealScalar

/-! # Scalar translation of a compact Cartan character formula -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField

namespace Langlands.Endoscopy.Real.ProductGlobalization

open NumberField Parameter CM

universe u v w
variable {s : Shape} {D : RealData.{w} s} {x : RealSum} {k : s.I → ℕ}

namespace Cartan

abbrev Index (s : Shape) := Fin (s.NO / 2)
abbrev Coordinates (s : Shape) := Index s → ℂˣ
abbrev Position (s : Shape) := Orthogonal s ↪ Index s
abbrev Move (s : Shape) := Equiv.Perm (Index s) × (Index s → Bool)

def act (p : Move s) (t : Coordinates s) : Coordinates s := fun j =>
  if p.2 j then (t (p.1 j))⁻¹ else t (p.1 j)

def translate (z : ℂˣ) (t : Coordinates s) : Coordinates s := fun j => z * t j

/-- Product of `1 - e^(-α)` in the order with increasing half-sum coordinates. -/
def roots (t : Coordinates s) : ℂ := ∏ j,
  (1 - ((t j)⁻¹ : ℂˣ).val ^ 2) ^ (s.NO % 2) *
    ∏ i ∈ Finset.Iio j, (1 - ((t j)⁻¹ * t i : ℂˣ).val) * (1 - ((t j * t i)⁻¹ : ℂˣ).val)

/-- The parameter and the half-sum are evaluated on the same coordinates.
Any unused coordinate of the parameter carries weight zero. -/
def numerator (p : Position s) (k : s.I → ℕ) (t : Coordinates s) : ℂˣ :=
  (∏ i : Orthogonal s, t (p i) ^ (k i.val / 2)) / ∏ j, t j ^ (j.val + s.NO % 2)

def expansion (p : Position s) (k : s.I → ℕ) (c : Move s → ℂ) (t : Coordinates s) : ℂ :=
  ∑ w : Move s, c w * (numerator p k (act w t) : ℂ) / roots (act w t)

/-- Work away from the fixed coordinates of inversion, also in type D. -/
def Regular (t : Coordinates s) : Prop :=
  (∀ j, ‖(t j : ℂ)‖ = 1 ∧ t j ^ 2 ≠ 1) ∧ ∀ w : Move s, roots (act w t) ≠ 0

variable {z : ℂˣ} (hz : z ^ 2 = 1)

include hz in
theorem act_translate (w : Move s) (t : Coordinates s) :
    act w (translate z t) = translate z (act w t) := by
  have hi : z⁻¹ = z := inv_eq_of_mul_eq_one_right (by rwa [← sq])
  funext j
  simp only [act, translate]
  split <;> simp [hi, mul_comm]

include hz in
theorem roots_translate (t : Coordinates s) : roots (translate z t) = roots t := by
  have hi : z⁻¹ = z := inv_eq_of_mul_eq_one_right (by rwa [← sq])
  have hsq : (z : ℂ) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, hz, Units.val_one]
  have hp (u v : ℂˣ) : z * u * (z * v) = u * v := by
    rw [mul_mul_mul_comm, ← sq, hz, one_mul]
  unfold roots translate
  simp only [hp, mul_inv, hi, Units.val_mul, mul_pow, hsq, one_mul]

include hz in
theorem Regular.translate {t : Coordinates s} (ht : Regular t) : Regular (Cartan.translate z t) := by
  have hsq : (z : ℂ) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, hz, Units.val_one]
  have hn := Complex.norm_eq_one_of_pow_eq_one hsq (by decide)
  constructor
  · intro j
    simp only [Cartan.translate, Units.val_mul, norm_mul, hn, one_mul, mul_pow, hz]
    exact ht.1 j
  · intro w
    rw [act_translate hz, roots_translate hz]
    exact ht.2 w

theorem numerator_translate (p : Position s) (k : s.I → ℕ) (z : ℂˣ) (t : Coordinates s) :
    numerator p k (translate z t) =
      (z ^ (∑ i : Orthogonal s, k i.val / 2) / z ^ s.rhoSum) * numerator p k t := by
  simp only [numerator, translate, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Shape.rhoSum, mul_div_mul_comm]

include hz in
theorem expansion_translate (p : Position s) (k : s.I → ℕ) (c : Move s → ℂ) (t : Coordinates s) :
    expansion p k c (translate z t) =
      ((z ^ (∑ i : Orthogonal s, k i.val / 2) / z ^ s.rhoSum : ℂˣ) : ℂ) * expansion p k c t := by
  rw [expansion, expansion, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [act_translate hz, numerator_translate, roots_translate hz, Units.val_mul]
  ring

/-- A restriction of a character to the second compact Cartan, with the
first factor fixed. Its scalar law uses the central character of the packet.
The expansion and one nonzero regular value are comparison hypotheses. -/
structure Character (a : D.Z →* ℂˣ) (x : RealSum) (k : s.I → ℕ) where
  position : Position s
  coeff : Move s → ℂ
  value : Coordinates s → ℂ
  formula : ∀ t, Regular t → value t = expansion position k coeff t
  central : ∀ z t, Regular t → value (translate (a z) t) = (D.centre x z : ℂ) * value t
  witness : ∃ t, Regular t ∧ value t ≠ 0

variable {a : D.Z →* ℂˣ}

theorem Character.centre (A : Character a x k) (hx : Discrete D x k) (ha : a ^ 2 = 1) :
    D.centre x = scalarCentre s a x := by
  obtain ⟨t,ht,hne⟩ := A.witness
  apply MonoidHom.ext
  intro z
  have hz : a z ^ 2 = 1 := by rw [← MonoidHom.pow_apply, ha, MonoidHom.one_apply]
  apply Units.ext
  apply mul_right_cancel₀ hne
  rw [← A.central z t ht, A.formula _ (ht.translate hz), expansion_translate hz,
    ← A.formula _ ht, scalarCentre, hx.scalarHalf_eq]
  rfl

end Cartan

/-- The same starting weights work in both fields, using only a Cartan
comparison for the real character calculation. -/
theorem Discrete.common_of_cartan (hx : Discrete D x k) (B : ℕ)
    (hs : DirectSumLStatement.{0}) (hc : D.AcceptsStandard)
    (a : D.Z →* ℂˣ) (ha : a ^ 2 = 1)
    (h : ∀ (y : RealSum) (l : s.I → ℕ), Discrete D y l → Nonempty (Cartan.Character a y l)) :
    let P := (scalarChart D a ha).problem B s.scalarResidues hx hs hc 1
    ∀ {K : Type u} [Field K] [NumberField K] {L : Type v} [Field L] [NumberField L]
      (T : CentralTests s K) (U : CentralTests s L) (u₀ : InfinitePlace K) (t : InfinitePlace L),
      CommonScales P u₀ (T.corrected P u₀ 1) t (U.corrected P t 1) :=
  hx.scalar_common a ha B hs hc fun y l hy => (Classical.choice (h y l hy)).centre hy ha

end Langlands.Endoscopy.Real.ProductGlobalization
