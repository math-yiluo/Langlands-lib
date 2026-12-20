import Langlands.Endoscopy.GenericIntertwining.SpectralStep

/-! # The two grades of a classical maximal step -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

/-- Spectral data of a summand and its dual. -/
structure GradedFactor where
  L : RegularL
  dual : RegularL
  eps : SpectralEpsilon

namespace GradedFactor

def gamma (a : GradedFactor) (s : ℂ) : ℂ :=
  (a.eps.val s : ℂ) * a.L.L.denominator s / a.dual.L.denominator (1 - s)

def inverseArthur (a : GradedFactor) (s : ℂ) : ℂ :=
  a.L.L.denominator (1 + s) / ((a.eps.val s : ℂ) * a.L.L.denominator s)

def ratio (a : GradedFactor) : ℂˣ := a.dual.value / a.L.value

/-- Separate the Weyl constant `c` from the correction `u` of the epsilon factor. -/
def step (a : GradedFactor) (c u : ℂˣ) (d : ℂ) (hd : d ≠ 0) : SpectralStep :=
  SpectralStep.atom c a.L a.dual (a.eps.scale u) d hd

variable (a : GradedFactor) (c u : ℂˣ) (d : ℂ) (hd : d ≠ 0)

theorem coefficient (z : ℂ) :
    (a.step c u d hd).coefficient z = (↑(u / c) : ℂ) * a.gamma (d * z) := by
  simp only [step, SpectralStep.atom, SpectralStep.coefficient, SpectralEpsilon.scale,
    gamma, Units.val_mul, Units.val_div_eq_div_val, div_mul_div_comm, mul_assoc]

theorem normalizer (z : ℂ) :
    (a.step c u d hd).normalizer z = (↑(c / u) : ℂ) * a.inverseArthur (d * z) := by
  simp only [step, SpectralStep.atom, SpectralStep.normalizer, SpectralEpsilon.scale,
    inverseArthur, Units.val_mul, Units.val_div_eq_div_val, div_mul_div_comm, mul_assoc]

theorem ratio_step : (a.step c u d hd).ratio = (a.ratio : ℂ) :=
  SpectralStep.ratio_atom ..

end GradedFactor

/-- Data over `E` for the tensor grade, over `F` for the second grade.
`extension` is the extension constant (one when `E = F`). -/
structure ClassicalMaximal where
  tensor : GradedFactor
  second : GradedFactor
  k : ℕ
  n₀ : ℕ
  extension : ℂˣ
  weyl : ℂˣ

namespace ClassicalMaximal

variable (x : ClassicalMaximal)

def lambda₀ : ℂˣ := x.extension ^ (x.k * x.n₀)

def step (d : ℂ) (hd : d ≠ 0) : SpectralStep :=
  (x.tensor.step x.weyl x.lambda₀ d hd).mul
    (x.second.step 1 1 (2 * d) (mul_ne_zero two_ne_zero hd))

def ratio : ℂˣ := x.tensor.ratio * x.second.ratio

variable (d : ℂ) (hd : d ≠ 0)

theorem coefficient (z : ℂ) : (x.step d hd).coefficient z =
    (↑(x.lambda₀ / x.weyl) : ℂ) * x.tensor.gamma (d * z) * x.second.gamma (2 * (d * z)) := by
  rw [step, SpectralStep.coefficient_mul, GradedFactor.coefficient, GradedFactor.coefficient,
    div_one, Units.val_one, one_mul, mul_assoc (2 : ℂ)]

theorem normalizer (z : ℂ) : (x.step d hd).normalizer z =
    (↑(x.weyl / x.lambda₀) : ℂ) * x.tensor.inverseArthur (d * z) *
      x.second.inverseArthur (2 * (d * z)) := by
  rw [step, SpectralStep.normalizer_mul, GradedFactor.normalizer, GradedFactor.normalizer,
    div_one, Units.val_one, one_mul, mul_assoc (2 : ℂ)]

theorem ratio_step : (x.step d hd).ratio = (x.ratio : ℂ) := by
  rw [step, SpectralStep.ratio_mul, GradedFactor.ratio_step, GradedFactor.ratio_step,
    ratio, Units.val_mul]

open Filter
open scoped Topology

theorem product_limit : Tendsto ((x.step d hd).coefficient * (x.step d hd).normalizer)
    (𝓝[≠] 0) (𝓝 (x.ratio : ℂ)) := by
  rw [← x.ratio_step d hd]
  exact (x.step d hd).product_limit

end ClassicalMaximal

end Langlands.Endoscopy.GenericIntertwining
