import Langlands.Endoscopy.CoTempered.IntegralSeries
import Mathlib.Algebra.Polynomial.Laurent

/-! # Laurent denominators at the bottom reflection -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open BlockOrders Plancherel RankinSelberg

universe g r
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} {b : ℕ+} {k n : ℕ}
  {A : Series.{g,r,0} (Parameters b k) K}
  {labels : Fin n → Coordinate b k}

namespace RootDenominator
variable {s t : Fin n → ℤ} {e : Fin k → ℝ} {d d' : Parameters b k → ℂ}

def mul (R : RootDenominator labels e s t d) (S : RootDenominator labels e s t d') :
    RootDenominator labels e s t (fun p => d p * d' p) where
  unit p := R.unit p * S.unit p
  entire := R.entire.mul S.entire
  nonzero := mul_ne_zero R.nonzero S.nonzero
  factors := R.factors ++ S.factors
  decomp p := by
    rw [R.decomp, S.decomp, List.map_append, List.prod_append, mul_mul_mul_comm]

end RootDenominator

/-- A representative of one valuation coordinate in the inducing Levi.
Its character along the mixed family is read off from a pair of weights
in different wings. -/
structure LaurentCrossing (A : Series.{g,r,0} (Parameters b k) K)
    (labels : Fin n → Coordinate b k) where
  i : Fin n
  j : Fin n
  lt : (labels i).wing < (labels j).wing
  m : A.D.M
  q : ℕ
  hq : 1 < q
  scale : ℂ
  ne : scale ≠ 0
  shift : ℂ
  character : ∀ p, ((A.χ p).val m : ℂ) =
    spectralPoint q (scale * ((labels i).weight p - (labels j).weight p) + shift)
  poly : LaurentPolynomial ℂ

namespace LaurentCrossing
variable (L : LaurentCrossing A labels)

def eval (z : unramifiedCharacters A.ν) : ℂ :=
  LaurentPolynomial.eval₂ (RingHom.id ℂ) (z.val L.m) L.poly

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
private theorem split :
    ∃ (d : ℕ) (P : Polynomial ℂ), ∀ z : unramifiedCharacters A.ν,
      L.eval z = (z.val L.m⁻¹ : ℂ) ^ d * P.eval (z.val L.m : ℂ) := by
  obtain ⟨d, P, h⟩ := LaurentPolynomial.exists_T_pow L.poly
  have eq : L.poly = LaurentPolynomial.T (-(d : ℤ)) * Polynomial.toLaurent P := by
    rw [h, mul_comm L.poly, ← mul_assoc, ← LaurentPolynomial.T_add,
      neg_add_cancel, LaurentPolynomial.T_zero, one_mul]
  refine ⟨d, P, fun z => ?_⟩
  rw [eval, eq, map_mul, LaurentPolynomial.eval₂_toLaurent, Polynomial.eval₂_id,
    LaurentPolynomial.eval₂_T, map_inv, zpow_neg, ← inv_zpow, zpow_natCast]
  rfl

variable (e : Fin k → ℝ)

local notation "s₀" => BlockOrders.bottom (exponent labels e) (wings labels)
local notation "s₁" => BlockOrders.bottom (exponent labels e) (-wings labels)

/-- Clear the negative powers by a character which is invertible at
every parameter. A single nonzero evaluation excludes the zero polynomial. -/
def denominator (hA : A.EntireTwists) (z : unramifiedCharacters A.ν) (hz : L.eval z ≠ 0) :
    RootDenominator labels e s₀ s₁ (fun p => L.eval (A.χ p)) := by
  classical
  let d := L.split.choose
  let P := L.split.choose_spec.choose
  have h (x : unramifiedCharacters A.ν) :
      L.eval x = (x.val L.m⁻¹ : ℂ) ^ d * P.eval (x.val L.m : ℂ) :=
    L.split.choose_spec.choose_spec x
  have hp : P ≠ 0 := by
    intro he
    apply hz
    rw [h, he, Polynomial.eval_zero, mul_zero]
  let R : RootPolynomial s₀ s₁ :=
    ⟨L.i, L.j, (bottom_crossing _ _ _ _).mpr L.lt, L.q, L.hq, P, hp, L.scale, L.ne, L.shift⟩
  refine ⟨fun p => ((A.χ p).val L.m⁻¹ : ℂ) ^ d, (hA _).pow d,
    pow_ne_zero _ (Units.ne_zero _), [R], fun p => ?_⟩
  rw [h, L.character, List.map_singleton, List.prod_singleton]
  rfl

def product (hA : A.EntireTwists) (z : unramifiedCharacters A.ν)
    (l : List (LaurentCrossing A labels)) (hz : (l.map (·.eval z)).prod ≠ 0) :
    RootDenominator labels e s₀ s₁ (fun p => (l.map (·.eval (A.χ p))).prod) := by
  induction l with
  | nil => exact ⟨fun _ => 1, analyticOnNhd_const, one_ne_zero, [], fun _ => (one_mul _).symm⟩
  | cons L l ih =>
    rw [List.map_cons, List.prod_cons, mul_ne_zero_iff] at hz
    exact (L.denominator e hA z hz.1).mul (ih hz.2)

end LaurentCrossing

namespace IntegralDiagram
variable (Y : IntegralDiagram.{g,r} b k K) (labels : Fin n → Coordinate b k)
  (e : Fin k → ℝ)

/-- Evaluate the Laurent factors of the bottom compact denominator at
the actual characters. Nonvanishing of each factor somewhere follows
from the convergence region of the continued integral. -/
def bottomDenominator (d : unramifiedRegularFunctions Y.P₀.ν)
    (h : d.val (Y.P₀.χ (exponents b e 0)) ≠ 0)
    (l : List (LaurentCrossing Y.P₀ labels))
    (eq : ∀ p, Y.bottom.cont.denominator.val (Y.P₀.χ p) =
      d.val (Y.P₀.χ p) * (l.map (·.eval (Y.P₀.χ p))).prod) :
    RootDenominator labels e (BlockOrders.bottom (exponent labels e) (wings labels))
      (BlockOrders.bottom (exponent labels e) (-wings labels)) Y.bottom.rational.den := by
  have hn : (l.map (·.eval (Y.P₀.χ Y.bottom.x))).prod ≠ 0 := by
    have hx := Y.bottom.den_ne Y.bottom.x Y.bottom.chamber.self_of_nhds
    rw [Y.bottom.den, eq] at hx
    exact (mul_ne_zero_iff.mp hx).2
  let U : RootDenominator labels e (BlockOrders.bottom (exponent labels e) (wings labels))
      (BlockOrders.bottom (exponent labels e) (-wings labels)) (fun p => d.val (Y.P₀.χ p)) :=
    ⟨_, Y.bottom.entire.regular d, h, [], fun _ => (mul_one _).symm⟩
  have heq : Y.bottom.rational.den =
      fun p => d.val (Y.P₀.χ p) * (l.map (·.eval (Y.P₀.χ p))).prod := funext eq
  rw [heq]
  exact U.mul (LaurentCrossing.product e Y.bottom.entire _ l hn)

/-- Laurent factors control the dotted arrow even if it has a pole at
the mark. For the reordering arrows use membership of the initial sets. -/
def matrixOfLaurent
    (left : Y.P₂.χ (exponents b e 0) ∈ Y.reorder.Ω)
    (right : (Y.P₂.translate Y.w₂).χ (exponents b e 0) ∈ Y.reorder'.Ω)
    (long : Y.long.rational.den (exponents b e 0) ≠ 0)
    (sorted : Y.sorted.rational.den (exponents b e 0) ≠ 0)
    (long' : Y.long'.rational.den (exponents b e 0) ≠ 0)
    (d : unramifiedRegularFunctions Y.P₀.ν)
    (h : d.val (Y.P₀.χ (exponents b e 0)) ≠ 0)
    (l : List (LaurentCrossing Y.P₀ labels))
    (eq : ∀ p, Y.bottom.cont.denominator.val (Y.P₀.χ p) =
      d.val (Y.P₀.χ p) * (l.map (·.eval (Y.P₀.χ p))).prod) :
    Y.upper.MatrixFactors e :=
  Y.matrix labels e (Y.reorder.den_ne _ left) long sorted (Y.reorder'.den_ne _ right)
    long' (Y.bottomDenominator labels e d h l eq)

end IntegralDiagram
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
