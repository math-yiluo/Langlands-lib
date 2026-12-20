import Langlands.LocalFactor.Analytic.ReciprocalEntire

/-! # Products of maximal normalizers on a complex line -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open LocalFactor Filter
open scoped Topology

/-- An L-factor presented by its entire reciprocal, regular at one. -/
structure RegularL where
  L : ReciprocalEntire
  regular : L.denominator 1 ≠ 0

def RegularL.value (L : RegularL) : ℂˣ := L.L.eval ⟨1, L.regular⟩

/-- An epsilon factor including any constant correction for induction. -/
structure SpectralEpsilon where
  val : ℂ → ℂˣ
  entire : Differentiable ℂ (fun s => (val s : ℂ))

def SpectralEpsilon.scale (c : ℂˣ) (e : SpectralEpsilon) : SpectralEpsilon where
  val s := c * e.val s
  entire := (differentiable_const (c : ℂ)).mul e.entire

/-- Along a parameter line, `base`, `plus`, `minus` are the reciprocals of
the L-factors at the parameter, at one plus the parameter and at one minus
the parameter for the dual. The central value of `base` may vanish. -/
structure SpectralStep where
  lambda : ℂˣ
  epsilon : SpectralEpsilon
  base : ℂ → ℂ
  plus : ℂ → ℂ
  minus : ℂ → ℂ
  base_entire : Differentiable ℂ base
  plus_entire : Differentiable ℂ plus
  minus_entire : Differentiable ℂ minus
  base_ne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), base z ≠ 0
  plus_ne : plus 0 ≠ 0
  minus_ne : minus 0 ≠ 0

namespace SpectralStep

/-- The gamma formula for the coefficient after comparison of local factors. -/
def coefficient (x : SpectralStep) (z : ℂ) : ℂ :=
  (x.epsilon.val z : ℂ) * x.base z / ((x.lambda : ℂ) * x.minus z)

/-- The Arthur normalizing scalar, interpreted off its singularities. -/
def normalizer (x : SpectralStep) (z : ℂ) : ℂ :=
  (x.lambda : ℂ) * x.plus z / ((x.epsilon.val z : ℂ) * x.base z)

/-- Value of the continued product at zero. -/
def ratio (x : SpectralStep) : ℂ := x.plus 0 / x.minus 0

theorem coefficient_meromorphic (x : SpectralStep) (S : Set ℂ) :
    MeromorphicOn x.coefficient S := by
  intro z _
  exact ((x.epsilon.entire.analyticAt z).meromorphicAt.mul
    (x.base_entire.analyticAt z).meromorphicAt).div
    (((differentiable_const (x.lambda : ℂ)).mul x.minus_entire).analyticAt z).meromorphicAt

theorem cancel (x : SpectralStep) : x.coefficient * x.normalizer =ᶠ[𝓝[≠] 0]
    fun z => x.plus z / x.minus z := by
  filter_upwards [x.base_ne] with z hz
  have he := Units.ne_zero (x.epsilon.val z)
  have hl := Units.ne_zero x.lambda
  simp only [Pi.mul_apply, coefficient, normalizer, div_mul_div_comm]
  rw [mul_comm (_ * x.minus z),
    mul_div_mul_left _ _ (mul_ne_zero he hz), mul_div_mul_left _ _ hl]

theorem analytic_ratio (x : SpectralStep) :
    AnalyticAt ℂ (fun z => x.plus z / x.minus z) 0 :=
  (x.plus_entire.analyticAt 0).div (x.minus_entire.analyticAt 0) x.minus_ne

theorem product_limit (x : SpectralStep) :
    Tendsto (x.coefficient * x.normalizer) (𝓝[≠] 0) (𝓝 x.ratio) :=
  (tendsto_congr' x.cancel).mpr (x.analytic_ratio.continuousAt.mono_left nhdsWithin_le_nhds)

/-- One graded constituent with argument `d * z`. -/
def atom (c : ℂˣ) (L D : RegularL) (e : SpectralEpsilon) (d : ℂ) (hd : d ≠ 0) :
    SpectralStep where
  lambda := c
  epsilon := ⟨fun z => e.val (d * z), e.entire.comp (differentiable_const d |>.mul differentiable_id)⟩
  base z := L.L.denominator (d * z)
  plus z := L.L.denominator (1 + d * z)
  minus z := D.L.denominator (1 - d * z)
  base_entire := L.L.entire.comp (differentiable_const d |>.mul differentiable_id)
  plus_entire := L.L.entire.comp (by fun_prop)
  minus_entire := D.L.entire.comp (by fun_prop)
  base_ne := by
    have h : Tendsto (fun z : ℂ => d * z) (𝓝[≠] 0) (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have h' : Continuous (fun z : ℂ => d * z) := by fun_prop
        simpa using (h'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact mul_ne_zero hd hz
    exact h.eventually (L.L.denominator_eventually_ne_zero 0)
  plus_ne := by simpa using L.regular
  minus_ne := by simpa using D.regular

theorem ratio_atom (c : ℂˣ) (L D : RegularL) (e : SpectralEpsilon) (d : ℂ) (hd : d ≠ 0) :
    (atom c L D e d hd).ratio = (↑(D.value / L.value) : ℂ) := by
  rw [Units.val_div_eq_div_val]
  change _ = (D.L.denominator 1)⁻¹ / (L.L.denominator 1)⁻¹
  simp [ratio, atom, div_eq_mul_inv, mul_comm]

/-- Combine inversion spaces by multiplying the five inputs separately. -/
def mul (x y : SpectralStep) : SpectralStep where
  lambda := x.lambda * y.lambda
  epsilon := ⟨fun z => x.epsilon.val z * y.epsilon.val z, x.epsilon.entire.mul y.epsilon.entire⟩
  base := x.base * y.base
  plus := x.plus * y.plus
  minus := x.minus * y.minus
  base_entire := x.base_entire.mul y.base_entire
  plus_entire := x.plus_entire.mul y.plus_entire
  minus_entire := x.minus_entire.mul y.minus_entire
  base_ne := (x.base_ne.and y.base_ne).mono fun _ h => mul_ne_zero h.1 h.2
  plus_ne := mul_ne_zero x.plus_ne y.plus_ne
  minus_ne := mul_ne_zero x.minus_ne y.minus_ne

theorem coefficient_mul (x y : SpectralStep) (z : ℂ) :
    (x.mul y).coefficient z = x.coefficient z * y.coefficient z := by
  simp only [mul, coefficient, Pi.mul_apply, Units.val_mul, div_mul_div_comm]
  rw [mul_mul_mul_comm (x.epsilon.val z : ℂ), mul_mul_mul_comm (x.lambda : ℂ)]

theorem normalizer_mul (x y : SpectralStep) (z : ℂ) :
    (x.mul y).normalizer z = x.normalizer z * y.normalizer z := by
  simp only [mul, normalizer, Pi.mul_apply, Units.val_mul, div_mul_div_comm]
  rw [mul_mul_mul_comm (x.lambda : ℂ), mul_mul_mul_comm (x.epsilon.val z : ℂ)]

theorem ratio_mul (x y : SpectralStep) : (x.mul y).ratio = x.ratio * y.ratio :=
  (div_mul_div_comm _ _ _ _).symm

def one : SpectralStep where
  lambda := 1
  epsilon := ⟨fun _ => 1, differentiable_const (1 : ℂ)⟩
  base _ := 1
  plus _ := 1
  minus _ := 1
  base_entire := differentiable_const _
  plus_entire := differentiable_const _
  minus_entire := differentiable_const _
  base_ne := Eventually.of_forall fun _ => one_ne_zero
  plus_ne := one_ne_zero
  minus_ne := one_ne_zero

def product : List SpectralStep → SpectralStep := List.foldr mul one

theorem coefficient_product (l : List SpectralStep) (z : ℂ) :
    (product l).coefficient z = (l.map (·.coefficient z)).prod := by
  induction l with
  | nil => simp [product, one, coefficient]
  | cons x l ih =>
    change (x.mul (product l)).coefficient z = _
    rw [coefficient_mul, ih, List.map_cons, List.prod_cons]

theorem normalizer_product (l : List SpectralStep) (z : ℂ) :
    (product l).normalizer z = (l.map (·.normalizer z)).prod := by
  induction l with
  | nil => simp [product, one, normalizer]
  | cons x l ih =>
    change (x.mul (product l)).normalizer z = _
    rw [normalizer_mul, ih, List.map_cons, List.prod_cons]

theorem ratio_product (l : List SpectralStep) :
    (product l).ratio = (l.map ratio).prod := by
  induction l with
  | nil => simp [product, one, ratio]
  | cons x l ih =>
    change (x.mul (product l)).ratio = _
    rw [ratio_mul, ih, List.map_cons, List.prod_cons]

end SpectralStep

end Langlands.Endoscopy.GenericIntertwining
