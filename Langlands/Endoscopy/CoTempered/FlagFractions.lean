import Langlands.Endoscopy.CoTempered.FlagSpectral
import Langlands.Endoscopy.CoTempered.FlagCoordinates
import Langlands.Representation.Plancherel.UnramifiedStableLimit

/-! # Character fractions from the mixed determinant valuations -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open Plancherel RankinSelberg _root_.Polynomial
open Plancherel.UnramifiedOperatorFamily

universe g r
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency.types false

variable {G : Type g} [Group G] [TopologicalSpace G] {K : OpenSubgroup G}
  {b : ℕ+} {k q : ℕ} {f : ℂ → ℂ}
  {A : Series.{g,r,0} (Parameters b k) K} {e : Fin k → ℝ}

/-- Regular functions on the full torus, with a prescribed quotient
on the line of descending exponents and a nonzero denominator there. -/
structure LineFraction (A : Series.{g,r,0} (Parameters b k) K) (e : Fin k → ℝ) (f : ℂ → ℂ) where
  num : unramifiedRegularFunctions A.ν
  den : unramifiedRegularFunctions A.ν
  regular : ∃ s, den.val (A.χ (exponents b e s)) ≠ 0
  value : ∀ s, let z := A.χ (exponents b e s)
    num.val z / den.val z = f s

namespace LineFraction

private theorem eval_at (P : Polynomial ℂ) (a : unramifiedRegularFunctions A.ν)
    (z : unramifiedCharacters A.ν) :
    (aeval a P).val z = P.eval (a.val z) := by
  rw [← regularEval_apply, ← Polynomial.aeval_algHom_apply, Polynomial.coe_aeval_eq_eval,
    regularEval_apply]

/-- Pull back the Laurent monomial by evaluating the corresponding
integral power of the Levi element, also for negative exponents. -/
def ofPoint (B : SpectralFraction q f) (hq : 1 < q) (m : A.D.M) (u : ℂ)
    (hu : ∀ s, u * ((A.χ (exponents b e s)).val m : ℂ) = spectralPoint q s) :
    LineFraction A e f := by
  let ι := algebraMap ℂ (unramifiedRegularFunctions A.ν)
  let T := ι u * unramifiedEvaluationRegular A.ν m
  let L := ι (u ^ B.power) * unramifiedEvaluationRegular A.ν (m ^ B.power)
  have ht : ∀ s, T.val (A.χ (exponents b e s)) = spectralPoint q s := hu
  have hl (s) : L.val (A.χ (exponents b e s)) = spectralPoint q s ^ B.power := by
    change u ^ B.power * ((A.χ (exponents b e s)).val (m ^ B.power) : ℂ) = _
    rw [map_zpow, Units.val_zpow_eq_zpow_val, ← mul_zpow, hu]
  refine ⟨ι (B.c : ℂ) * L * aeval T B.num, aeval T B.den, ?_, ?_⟩
  · obtain ⟨a,ha⟩ := B.right hq
    refine ⟨((a + 1 : ℝ) : ℂ), ?_⟩
    rw [eval_at (A := A), ht]
    exact (ha _ (by simp)).2.1
  · intro s
    let z := A.χ (exponents b e s)
    change (B.c : ℂ) * L.val z * (aeval T B.num).val z / (aeval T B.den).val z = f s
    rw [eval_at (A := A), eval_at (A := A)]
    dsimp only [z]
    rw [ht, hl, B.value]

end LineFraction

private theorem shift_sum (a : Index b k → ℤ) (s : ℂ) :
    (∑ i, exponents b e s i * (a i : ℂ)) =
      (∑ i, exponents b e 0 i * (a i : ℂ)) + s * ((∑ i, a (.inl i) : ℤ) : ℂ) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_right_comm _ _ (s * _),
    Int.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply congrArg (· + _)
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [exponents,Sum.elim_inl]
  ring

/-- Correct for the constant shift of the moving exponents. A Levi
element of total moving order `r` gives the spectral coordinate for
residue cardinality `q ^ r`. -/
theorem shifted_coordinate (a : Index b k → ℤ) {r : ℕ} (h : ∑ i, a (.inl i) = (r : ℤ))
    (hq : 1 < q) (s : ℂ) :
    (Complex.exp (-(∑ i, exponents b e 0 i * (a i : ℂ)) * (Real.log q : ℂ)))⁻¹ *
      Complex.exp (-(∑ i, exponents b e s i * (a i : ℂ)) * (Real.log q : ℂ)) =
      spectralPoint (q ^ r) s := by
  have hp : (0 : ℝ) < q := by exact_mod_cast Nat.zero_lt_one.trans hq
  have he := LocalFactor.spectralParameter_eq_cpow ((q : ℝ) ^ r) (pow_pos hp r) s
  change Complex.exp (-s * (Real.log ((q : ℝ) ^ r) : ℂ)) = _ at he
  rw [spectralPoint, Nat.cast_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← he,
    shift_sum a s, h, Int.cast_natCast, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  ring

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining

universe u
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

universe v
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {b : ℕ+} {k : ℕ} {e : Fin k → ℝ} {f : ℂ → ℂ}

namespace FlagSeries
attribute [local instance] affine
variable (X : FlagSeries.{u,v} G b k) (C : FlagCompact G)
local notation "q₀" => LocalField.residueCardinality F
local notation "H₀" => Valuations.orders X.r X.δ

/-- Evaluate the spectral ratio on the actual Levi of a flag node. -/
def fraction {r : ℕ} (B : SpectralFraction (q₀ ^ r) f) (hr : 0 < r)
    (m : parabolicLeviPointSubgroup X.p X.l) (hm : ∑ i, ((H₀) m).toAdd (.inl i) = (r : ℤ)) :
    LineFraction (X.series C) e f := by
  have hq := LocalField.residueCardinality_gt_one F
  let u := (((X.series C).χ (exponents b e 0)).val m : ℂ)⁻¹
  refine LineFraction.ofPoint (A := X.series C) B (one_lt_pow₀ hq hr.ne') m u ?_
  exact fun s => shifted_coordinate (e := e) ((H₀) m).toAdd hm hq s

/-- Use the prescribed compact orbit mass with the constructed
numerator and denominator. -/
def scaleOfLine (B : LineFraction (X.series C) e f) (c : ℝ≥0) (hc : c ≠ 0) : Scale X C where
  mass := c
  nonzero := hc
  num := B.num
  den := B.den
  regular := ⟨exponents b e B.regular.choose, B.regular.choose_spec⟩

end FlagSeries
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
