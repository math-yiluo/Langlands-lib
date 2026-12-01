import Langlands.KTheory.ArchimedeanMooreSymbolStatement
import Langlands.KTheory.MilnorK2Laws
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Proof of Moore's theorem for continuous bilinear archimedean Steinberg symbols

This file proves `ArchimedeanMooreSymbolStatement` as `archimedeanMooreSymbol`.

Moore, `moore-1968-group-extensions` (SHA-256
`dfd467339cc20e6eb9bd5d3fbdb06ea2fea8efebdeb479ccaaa4a12529a740d4`), §3: Definition 3.1 on
p. 169, the real sign cocycle `b₀` on p. 170, Theorem 3.2 on pp. 171–172 (page numbers
printed at the foot of the pages). Skew symmetry `s a b * s b a = 1` is
`SteinbergSymbol.mul_swap` (Milnor, *Introduction to Algebraic K-Theory* (1971), printed
pp. 94–95), imported from `Langlands.KTheory.MilnorK2Laws`.

The route differs from Moore's, which passes to circle-valued cocycles by duality and uses
`H²(k*, T) = 0`. Here: a continuous symbol is trivial on every continuous one-parameter
subgroup `ℝ → Fˣ`, by skew symmetry on the diagonal, powers of a common element at rational
parameters, and density of `ℚ` in `ℝ`; Hausdorffness of the coefficient group makes the
locus where the symbol is `1` closed. Over `ℝ` the positive units are such a subgroup and are
squares, so a symbol depends only on the signs. Over `ℂ` every unit is an `n`-th power, so the
roots of unity on the circle pair trivially with every unit, continuity extends this to the
whole circle, and the radial part is again a one-parameter subgroup. Local compactness and
separability of the coefficient group are not used.
-/

namespace Langlands.KTheory

open Multiplicative (ofAdd)

universe u

variable {F A : Type*} [Field F] [CommGroup A]

/-- A Steinberg symbol as a homomorphism in its first argument. -/
private def symbolLeft (s : SteinbergSymbol F A) (b : Fˣ) : Fˣ →* A :=
  MonoidHom.mk' (fun a ↦ s a b) fun a a' ↦ s.map_mul_left a a' b

/-- A Steinberg symbol as a homomorphism in its second argument. -/
private def symbolRight (s : SteinbergSymbol F A) (a : Fˣ) : Fˣ →* A :=
  MonoidHom.mk' (fun b ↦ s a b) fun b b' ↦ s.map_mul_right a b b'

/-- If `a ^ n = 1`, then `a` pairs trivially with every `n`-th power. -/
private theorem symbol_eq_one_of_pow_eq_one (s : SteinbergSymbol F A) (a c : Fˣ) {n : ℕ}
    (ha : a ^ n = 1) : s a (c ^ n) = 1 := calc
  s a (c ^ n) = s a c ^ n := (symbolRight s a).map_pow c n
  _ = s (a ^ n) c := ((symbolLeft s c).map_pow a n).symm
  _ = 1 := ha ▸ (symbolLeft s c).map_one

/-- By skew symmetry, `s b a = 1` implies `s a b = 1`. -/
private theorem symbol_eq_one_of_swap (s : SteinbergSymbol F A) {a b : Fˣ}
    (h : s b a = 1) : s a b = 1 := by
  simpa only [h, mul_one] using s.mul_swap a b

/-- A jointly continuous symbol with Hausdorff values is trivial on the image of a continuous
homomorphism `e : ℝ → Fˣ`: `s (e x) (e y) = 1` for all real `x, y`. -/
private theorem symbol_on_real_parameter_eq_one [TopologicalSpace F] [TopologicalSpace A]
    [T2Space A] (s : SteinbergSymbol F A)
    (hs : Continuous (fun p : Fˣ × Fˣ ↦ s p.1 p.2))
    (e : Multiplicative ℝ →* Fˣ) (he : Continuous (fun t : ℝ ↦ e (ofAdd t)))
    (x y : ℝ) : s (e (ofAdd x)) (e (ofAdd y)) = 1 := by
  have diagonal (t : ℝ) : s (e (ofAdd t)) (e (ofAdd t)) = 1 := by
    let z := e (ofAdd (t / 2))
    have hz : z ^ 2 = e (ofAdd t) := by
      rw [← map_pow, ← ofAdd_nsmul, two_nsmul, add_halves]
    have hsq : s z z ^ 2 = 1 := by simpa only [pow_two] using s.mul_swap z z
    rw [← hz]
    calc
      s (z ^ 2) (z ^ 2) = s (z ^ 2) z ^ 2 := (symbolRight s (z ^ 2)).map_pow z 2
      _ = 1 := by rw [show s (z ^ 2) z = 1 from (symbolLeft s z).map_pow z 2 |>.trans hsq,
        one_pow]
  by_cases hy : y = 0
  · rw [hy, ofAdd_zero, map_one]
    exact (symbolRight s (e (ofAdd x))).map_one
  have hcont : Continuous (fun t : ℝ ↦ s (e (ofAdd (t * y))) (e (ofAdd y))) :=
    hs.comp ((he.comp (continuous_id.mul continuous_const)).prodMk continuous_const)
  have ht (t : ℝ) : s (e (ofAdd (t * y))) (e (ofAdd y)) = 1 := by
    refine Rat.denseRange_cast.induction_on t (isClosed_eq hcont continuous_const) ?_
    intro q
    let u := y / (q.den : ℝ)
    have hnum : e (ofAdd ((q : ℝ) * y)) = e (ofAdd u) ^ q.num := by
      rw [← map_zpow, ← ofAdd_zsmul, zsmul_eq_mul, Rat.cast_def]
      congr 2
      dsimp only [u]
      ring
    have hden : e (ofAdd y) = e (ofAdd u) ^ q.den := by
      rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
      congr 2
      dsimp only [u]
      rw [mul_comm, div_mul_cancel₀ _ (by exact_mod_cast q.den_nz)]
    change s (e (ofAdd ((q : ℝ) * y))) (e (ofAdd y)) = 1
    rw [hnum, hden]
    let z := e (ofAdd u)
    calc
      s (z ^ q.num) (z ^ q.den) = s (z ^ q.num) z ^ q.den :=
        (symbolRight s (z ^ q.num)).map_pow z q.den
      _ = (s z z ^ q.num) ^ q.den :=
        congrArg (· ^ q.den) ((symbolLeft s z).map_zpow z q.num)
      _ = 1 := by rw [diagonal u, one_zpow, one_pow]
  simpa only [div_mul_cancel₀ x hy] using ht (x / y)

/-- The real exponential as a homomorphism `(ℝ, +) → ℝˣ`. -/
private noncomputable def realExpUnits : Multiplicative ℝ →* ℝˣ :=
  Real.expMonoidHom.toHomUnits

/-- The real exponential into `ℝˣ` is continuous. -/
private theorem continuous_realExpUnits :
    Continuous (fun t : ℝ ↦ realExpUnits (ofAdd t)) :=
  Units.isEmbedding_val₀.continuous_iff.mpr Real.continuous_exp

/-- Every positive real unit is the exponential of its logarithm. -/
private theorem realExpUnits_log (a : ℝˣ) (ha : 0 < (a : ℝ)) :
    realExpUnits (ofAdd (Real.log (a : ℝ))) = a :=
  Units.ext (Real.exp_log ha)

variable [TopologicalSpace A] [T2Space A]

/-- A jointly continuous real symbol is trivial on pairs whose first entry is positive:
positive units pair trivially with positive units by the one-parameter lemma, and with `-1`
because they are squares. -/
private theorem real_symbol_eq_one_of_pos (s : SteinbergSymbol ℝ A)
    (hs : Continuous (fun p : ℝˣ × ℝˣ ↦ s p.1 p.2))
    (a b : ℝˣ) (ha : 0 < (a : ℝ)) : s a b = 1 := by
  have positivePair (c : ℝˣ) (hc : 0 < (c : ℝ)) : s a c = 1 := by
    simpa only [realExpUnits_log a ha, realExpUnits_log c hc] using
      symbol_on_real_parameter_eq_one s hs realExpUnits continuous_realExpUnits
        (Real.log (a : ℝ)) (Real.log (c : ℝ))
  rcases lt_or_gt_of_ne b.ne_zero with hb | hb
  · have hneg : s a (-1) = 1 := by
      apply symbol_eq_one_of_swap
      let r := Units.mk0 (Real.sqrt (a : ℝ)) (Real.sqrt_pos.mpr ha).ne'
      have hr : r ^ 2 = a := Units.ext (Real.sq_sqrt ha.le)
      rw [← hr]
      exact symbol_eq_one_of_pow_eq_one s (-1) r (by simp [pow_two])
    rw [show b = (-1) * (-b) by simp, s.map_mul_right, hneg,
      positivePair (-b) (by simpa only [Units.val_neg] using neg_pos.mpr hb), one_mul]
  · exact positivePair b hb

/-- The unit underlying `realQuadraticNegOne` is `-1`. -/
private theorem realQuadraticNegOne_val : (realQuadraticNegOne : ℝˣ) = -1 :=
  Units.ext (by simp)

/-- `realQuadraticHilbertSymbol` takes both values: `1` at `(1, 1)` and `-1` at `(-1, -1)`. -/
private theorem realQuadraticHilbertSymbol_surjective :
    Function.Surjective (fun p : ℝˣ × ℝˣ ↦ realQuadraticHilbertSymbol p.1 p.2) := by
  intro z
  rcases sq_eq_one_iff.mp ((mem_rootsOfUnity' 2 z.val).mp z.property) with h | h
  · refine ⟨(1, 1), ?_⟩
    change realQuadraticHilbertSymbol 1 1 = z
    simpa only [map_one, MonoidHom.one_apply] using
      (Subtype.ext (Units.ext h) : z = 1).symm
  · refine ⟨(-1, -1), ?_⟩
    change realQuadraticHilbertSymbol (-1) (-1) = z
    rw [realQuadraticHilbertSymbol_apply, ite_eq_left (by simp)]
    exact (Subtype.ext (Units.ext (h.trans coe_realQuadraticNegOne.symm))).symm

/-- The real clause: a jointly continuous symbol on `ℝ` is `f ∘ realQuadraticHilbertSymbol` for
exactly one `f`, namely `z ↦ s z (-1)` on `rootsOfUnity 2 ℝ`. -/
private theorem real_symbol_factors (s : SteinbergSymbol ℝ A)
    (hs : Continuous (fun p : ℝˣ × ℝˣ ↦ s p.1 p.2)) :
    ∃! f : rootsOfUnity 2 ℝ →* A, ∀ a b, s a b = f (realQuadraticHilbertSymbol a b) := by
  let f := (symbolLeft s (-1)).comp (rootsOfUnity 2 ℝ).subtype
  have hfactor (a b : ℝˣ) : s a b = f (realQuadraticHilbertSymbol a b) := by
    let sign (c : ℝˣ) : ℝˣ := if (c : ℝ) < 0 then -1 else 1
    have positive (c : ℝˣ) : 0 < ((c / sign c : ℝˣ) : ℝ) := by
      rcases lt_or_gt_of_ne c.ne_zero with hc | hc
      · simp [sign, hc, div_eq_mul_inv]
      · simpa [sign, hc.not_gt] using hc
    calc
      s a b = s (a / sign a * sign a) (b / sign b * sign b) := by simp
      _ = s (sign a) (sign b) := by
        rw [s.map_mul_left, real_symbol_eq_one_of_pos s hs _ _ (positive a), one_mul,
          s.map_mul_right, symbol_eq_one_of_swap s
            (real_symbol_eq_one_of_pos s hs _ _ (positive b)), one_mul]
      _ = f (realQuadraticHilbertSymbol a b) := by
        have hleft : s (1 : ℝˣ) (1 : ℝˣ) = 1 := (symbolLeft s 1).map_one
        have hleftNeg : s (1 : ℝˣ) (-1) = 1 := (symbolLeft s (-1)).map_one
        have hneg : f realQuadraticNegOne = s (-1) (-1) := by
          change s (realQuadraticNegOne : ℝˣ) (-1) = s (-1) (-1)
          rw [realQuadraticNegOne_val]
        by_cases ha : (a : ℝ) < 0 <;> by_cases hb : (b : ℝ) < 0 <;>
          simp [realQuadraticHilbertSymbol_apply, sign, ha, hb, hneg, hleft, hleftNeg,
            show s (-1) 1 = 1 from (symbolRight s (-1)).map_one]
  refine ⟨f, hfactor, ?_⟩
  intro g hg
  apply MonoidHom.ext
  intro z
  obtain ⟨⟨a, b⟩, rfl⟩ := realQuadraticHilbertSymbol_surjective z
  exact (hg a b).symm.trans (hfactor a b)

/-- The complex exponential as a homomorphism `(ℂ, +) → ℂˣ`. -/
private noncomputable def complexExpUnits : Multiplicative ℂ →* ℂˣ :=
  Complex.expMonoidHom.toHomUnits

/-- The complex exponential into `ℂˣ` is continuous. -/
private theorem continuous_complexExpUnits :
    Continuous (fun z : ℂ ↦ complexExpUnits (ofAdd z)) :=
  Units.isEmbedding_val₀.continuous_iff.mpr Complex.continuous_exp

/-- The positive radii `t ↦ exp t` as a homomorphism `(ℝ, +) → ℂˣ`. -/
private noncomputable def complexRadialUnits : Multiplicative ℝ →* ℂˣ :=
  (Units.map Complex.ofRealHom.toMonoidHom).comp realExpUnits

/-- The positive radii depend continuously on the parameter. -/
private theorem continuous_complexRadialUnits :
    Continuous (fun t : ℝ ↦ complexRadialUnits (ofAdd t)) :=
  Units.isEmbedding_val₀.continuous_iff.mpr (Complex.continuous_ofReal.comp Real.continuous_exp)

/-- The circle parametrized by turns: `t ↦ exp (2πit)` in `ℂˣ`. -/
private noncomputable def complexCircleUnits (t : ℝ) : ℂˣ :=
  complexExpUnits (ofAdd (((t * (2 * Real.pi) : ℝ) : ℂ) * Complex.I))

/-- The circle parametrization is continuous. -/
private theorem continuous_complexCircleUnits : Continuous complexCircleUnits :=
  continuous_complexExpUnits.comp
    ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const)

/-- At a rational parameter `q`, the circle point has order dividing the denominator of `q`. -/
private theorem complexCircleUnits_rat_pow (q : ℚ) : complexCircleUnits (q : ℝ) ^ q.den = 1 := by
  apply Units.ext
  change Complex.exp (((((q : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * Complex.I) ^ q.den = 1
  rw [← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    ← mul_assoc]
  have hq : (q.den : ℝ) * (q : ℝ) = q.num := by
    rw [mul_comm, Rat.cast_def, div_mul_cancel₀ _ (by exact_mod_cast q.den_nz)]
  rw [hq, Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc]
  simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
    Complex.exp_int_mul_two_pi_mul_I q.num

/-- Every complex unit is an `n`-th power for `n ≠ 0`, by the complex logarithm. -/
private theorem complexUnits_pow_surjective (n : ℕ) (hn : n ≠ 0) (a : ℂˣ) :
    ∃ b : ℂˣ, b ^ n = a := by
  refine ⟨complexExpUnits (ofAdd (Complex.log (a : ℂ) / n)), Units.ext ?_⟩
  change Complex.exp (Complex.log (a : ℂ) / n) ^ n = (a : ℂ)
  rw [← Complex.exp_nat_mul, mul_comm, div_mul_cancel₀ _ (by exact_mod_cast hn),
    Complex.exp_log a.ne_zero]

/-- A jointly continuous complex symbol is trivial on circle points in the first argument:
at rational parameters by finite order and divisibility of `ℂˣ`, then by density of `ℚ`. -/
private theorem complex_symbol_on_circle_eq_one (s : SteinbergSymbol ℂ A)
    (hs : Continuous (fun p : ℂˣ × ℂˣ ↦ s p.1 p.2)) (t : ℝ) (b : ℂˣ) :
    s (complexCircleUnits t) b = 1 := by
  have hc : Continuous (fun t : ℝ ↦ s (complexCircleUnits t) b) :=
    hs.comp (continuous_complexCircleUnits.prodMk continuous_const)
  refine Rat.denseRange_cast.induction_on t (isClosed_eq hc continuous_const) ?_
  intro q
  obtain ⟨r, hr⟩ := complexUnits_pow_surjective q.den q.den_nz b
  change s (complexCircleUnits (q : ℝ)) b = 1
  rw [← hr]
  exact symbol_eq_one_of_pow_eq_one s _ _ (complexCircleUnits_rat_pow q)

/-- Polar decomposition: every complex unit is a positive radius times a circle point. -/
private theorem complexUnits_radial_mul_circle (a : ℂˣ) :
    complexRadialUnits (ofAdd (Real.log ‖(a : ℂ)‖)) *
      complexCircleUnits (Complex.arg (a : ℂ) / (2 * Real.pi)) = a := by
  apply Units.ext
  change (Real.exp (Real.log ‖(a : ℂ)‖) : ℂ) *
    Complex.exp (((_ / (2 * Real.pi) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = (a : ℂ)
  rw [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero), Complex.ofReal_exp,
    ← Complex.exp_add]
  exact Complex.exp_log a.ne_zero

/-- The complex clause: a jointly continuous symbol on `ℂ` is trivial. -/
private theorem complex_symbol_eq_one (s : SteinbergSymbol ℂ A)
    (hs : Continuous (fun p : ℂˣ × ℂˣ ↦ s p.1 p.2)) (a b : ℂˣ) : s a b = 1 := by
  let x := Real.log ‖(a : ℂ)‖
  let y := Real.log ‖(b : ℂ)‖
  let t := Complex.arg (a : ℂ) / (2 * Real.pi)
  let u := Complex.arg (b : ℂ) / (2 * Real.pi)
  have ha : complexRadialUnits (ofAdd x) * complexCircleUnits t = a :=
    complexUnits_radial_mul_circle a
  have hb : complexRadialUnits (ofAdd y) * complexCircleUnits u = b :=
    complexUnits_radial_mul_circle b
  calc
    s a b = s (complexRadialUnits (ofAdd x) * complexCircleUnits t)
        (complexRadialUnits (ofAdd y) * complexCircleUnits u) := by rw [ha, hb]
    _ = 1 := by
      rw [s.map_mul_left, complex_symbol_on_circle_eq_one s hs, mul_one, s.map_mul_right,
        symbol_eq_one_of_swap s (complex_symbol_on_circle_eq_one s hs _ _), mul_one]
      exact symbol_on_real_parameter_eq_one s hs complexRadialUnits
        continuous_complexRadialUnits x y

/-- Moore's Theorem 3.2 for continuous bilinear Steinberg symbols on `ℝ` and `ℂ`
(`ArchimedeanMooreSymbolStatement`), for coefficients in every universe `u`. -/
theorem archimedeanMooreSymbol : ArchimedeanMooreSymbolStatement.{u} := by
  intro A _ _ _ _ _ _
  exact ⟨real_symbol_factors, complex_symbol_eq_one⟩

end Langlands.KTheory
