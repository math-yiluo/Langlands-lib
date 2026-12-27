import Langlands.Endoscopy.Weighted.UnweightedTransfer
import Langlands.Ngo.Ordinary

/-! # Class comparisons for the unweighted Lie identity -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open ActionOrbital MeasureTheory

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {ι : Type*}

namespace LieSumData

variable (S : LieSumData F) (m : S.Measures) (w : S.C → ℂ)
  (z : ℂ) (a b : ι → ℂ)

/-- Match classes, their coefficients, and the individual normalized orbital integrals
up to a common change of measure. -/
def MatchesClasses : Prop :=
  ∃ e : S.C ≃ ι, ∀ c, w c = a (e c) ∧
    (lieDiscriminantFactor F (S.point c) : ℂ) *
      orbitalIntegral S.G (S.point c) (m.ν c) (unitTest S.U) = z * b (e c)

variable {S m w z a b}

theorem MatchesClasses.value_eq [Fintype ι] (h : S.MatchesClasses m w z a b) :
    S.unweightedValue m w = z * ∑ i, a i * b i := by
  obtain ⟨e, he⟩ := h
  let := Fintype.ofFinite S.C
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv e _ _ fun c => by rw [(he c).1, (he c).2, mul_left_comm]

/-- The more detailed comparison with unnormalized integrals. The absolute
value of the discriminant on every class is `q⁻ⁿ`. -/
def MatchesUnits (S : LieSumData F) (m : S.Measures) (w : S.C → ℂ) (q n : ℕ)
    (z : ℂ) (a b : ι → ℂ) : Prop :=
  ∃ e : S.C ≃ ι, ∀ c, w c = a (e c) ∧
    LocalField.residueNormalizedAbsoluteValue F (lieDiscriminant F (S.point c)) =
      ((q : ℝ) ^ n)⁻¹ ∧
    orbitalIntegral S.G (S.point c) (m.ν c) (unitTest S.U) = z * b (e c)

/-- Square-root factor at a point of discriminant valuation `n`. -/
def discScale (q n : ℕ) : ℂ := (Real.sqrt (((q : ℝ) ^ n)⁻¹) : ℂ)

variable {q n : ℕ}

theorem MatchesUnits.normalized (h : S.MatchesUnits m w q n z a b) :
    S.MatchesClasses m w (discScale q n * z) a b := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun c => ⟨(he c).1, ?_⟩⟩
  rw [lieDiscriminantFactor, (he c).2.1, (he c).2.2, ← mul_assoc]
  rfl

/-- The valuation difference `2r` exactly accounts for the factor in Ngô 1.11.1. -/
theorem discScale_add_twice (hq : 0 < q) (n r : ℕ) :
    discScale q (n + 2 * r) * (q : ℂ) ^ r = discScale q n := by
  unfold discScale
  rw [pow_add, Nat.mul_comm 2 r, pow_mul, Real.sqrt_inv, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity), Real.sqrt_inv, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]
  have hp : (q : ℂ) ^ r ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne')
  rw [mul_inv_rev, mul_right_comm, inv_mul_cancel₀ hp, one_mul]

end LieSumData
end Langlands.Endoscopy.Weighted

open AlgebraicGeometry CategoryTheory MeasureTheory Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.GaloisCocycle
open Langlands.GroupScheme.ActionStabilizer Langlands.AlgebraicGeometry.PointTopology
open Langlands.Endoscopy Langlands.Endoscopy.Weighted Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit
open Endoscopy.ActionOrbital Endoscopy.StableOrbit Endoscopy.TwistedConjugacy

set_option maxHeartbeats 1600000

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

section Classes

universe u
attribute [local instance] fieldL algebraL galoisL closedL topL ringL t2L RelativeVector.affine

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {J : CommGroupScheme (Spec (.of k))}
  [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom] (d : ReductiveLieOrbit J)

local notation "B" => d.G.affinePoints (CommAlgCat.of k d.L)
local notation "Γ" => (d.L ≃ₐ[k] d.L)
local notation "x" => fixedSection d.L d.point
local notation "X" => (cover k d.L ⟶ d.lie.X)

local instance : IsAffine d.G.X.left := by
  have := d.reductive.isAffineHom
  exact isAffine_of_isAffineHom d.G.X.hom
local instance : LocallyOfFiniteType d.G.X.hom := by
  have := d.reductive.smooth
  infer_instance
local instance : MulAction Γ X := galoisOnSections d.L d.lie.X
local instance : MulAction B X := actionOnSections d.L d.lie.adjointAction
local instance : SMulDistribClass Γ B X := galoisOnSections_distrib d.L d.lie.adjointAction
local instance : Finite (RationalClasses B x) := d.finite
local instance : TopologicalSpace B := d.G.affinePointsTopologicalSpace _
local instance : IsTopologicalGroup B := d.G.affinePointsIsTopologicalGroup _
local instance : MeasurableSpace (fixedGroup Γ B) := borel _
local instance : TopologicalSpace (rationalPoints J.toGrp) := rationalPointTopology k J.X
local instance : MeasurableSpace (rationalPoints J.toGrp) := borel _
local instance : BorelSpace (rationalPoints J.toGrp) := ⟨rfl⟩
local instance : IsTopologicalGroup (rationalPoints J.toGrp) := rationalPoint_isTopologicalGroup k J.toGrp

variable (dt : pointMeasure J) [dt.IsHaarMeasure] (S : LieSumData F) (m : S.Measures)
  (w : S.C → ℂ) (q n : ℕ) (z : ℂ) (χ : TorusH1 k d.L J →* ℂˣ)

/-- The ambient comparison matches the inverse cocharacter weights of the chart
with the cohomological character evaluated at the transporter from the chosen point. -/
def MatchesKappaClasses : Prop :=
  S.MatchesUnits m w q n z
    (fun c => lieOrbitWeight d χ (invariant B x (GaloisPoint.conjugate_isLocallyConstant k d.L d.G)
      ((d.family dt).repr c)))
    (classIntegral B x (d.family dt) (unitTest (lieUnitSet d.model d.integralLie d.lie d.L)))

/-- The endoscopic comparison uses all the rational classes, with coefficient one. -/
def MatchesStableClasses : Prop :=
  S.MatchesUnits m (fun _ => 1) q n z (fun _ => 1)
    (classIntegral B x (d.family dt) (unitTest (lieUnitSet d.model d.integralLie d.lie d.L)))

variable {d dt S m w q n z χ}

theorem MatchesKappaClasses.value_eq (h : MatchesKappaClasses d dt S m w q n z χ) :
    S.unweightedValue m w = LieSumData.discScale q n * z * kappaLieIntegral d dt χ := by
  let := Fintype.ofFinite (RationalClasses B x)
  exact LieSumData.MatchesClasses.value_eq (LieSumData.MatchesUnits.normalized h)

theorem MatchesStableClasses.value_eq (h : MatchesStableClasses d dt S m q n z) :
    S.unweightedValue m (fun _ => 1) = LieSumData.discScale q n * z * d.orbital dt := by
  let := Fintype.ofFinite (RationalClasses B x)
  have he := LieSumData.MatchesClasses.value_eq (LieSumData.MatchesUnits.normalized h)
  simp only [one_mul] at he
  exact he

end Classes

namespace OrdinaryPair

set_option synthInstance.maxHeartbeats 100000

attribute [local instance] baseField finite field valuation topology localField algebra
  fieldL algebraL galoisL closedL cameral_isAffine cameral_locallyOfFiniteType

variable (P : OrdinaryPair) (S : LieSumData F) (m : S.Measures) (w : S.C → ℂ)
  (T : LieSumData F) (l : T.Measures)

/-- Realize both class systems at a single integral section. The change in the
valuation of the discriminant is twice the order of the complementary resultant.
The factor for changing quotient measures is the same on both sides. -/
def MatchesSums : Prop :=
  letI : TopologicalSpace (rationalPoints P.J.group.toGrp) := rationalPointTopology P.F P.J.group.X
  letI : TopologicalSpace (rationalPoints P.K.group.toGrp) := rationalPointTopology P.F P.K.group.X
  letI : MeasurableSpace (rationalPoints P.J.group.toGrp) := borel _
  letI : MeasurableSpace (rationalPoints P.K.group.toGrp) := borel _
  ∃ (dt : pointMeasure P.J.group) (du : pointMeasure P.K.group)
    (_ : dt.IsHaarMeasure) (_ : du.IsHaarMeasure) (χ : _)
    (a : P.d.P.F.obj (op (Over.mk P.geometricDisc))) (U : Finset P.D.X)
    (h : IsComplementaryHalf P.D.datum P.d.H.datum U) (n : ℕ) (z : ℝ),
    P.Matching dt du ∧ P.HasCharacter χ ∧ P.resultant a h ≠ 0 ∧ 0 < z ∧
    MatchesKappaClasses P.s dt S m w (Nat.card P.k)
      (n + 2 * (P.resultant a h).order.toNat) z χ ∧
    MatchesStableClasses P.t du T l (Nat.card P.k) n z

variable {P S m w T l}

/-- Ngô 1.11.1 in an identified pair of class systems, with discriminants included. -/
theorem MatchesSums.unweighted (h : P.MatchesSums S m w T l) (hP : P.Comparison) :
    S.unweightedValue m w = T.unweightedValue l (fun _ => 1) := by
  obtain ⟨dt, du, _, _, χ, a, U, hU, n, z, hm, hχ, -, -, hG, hH⟩ := h
  rw [hG.value_eq, hH.value_eq, hP dt du hm χ hχ a hU, ← mul_assoc, mul_right_comm
    (LieSumData.discScale _ _) (z : ℂ) (_ ^ _), LieSumData.discScale_add_twice Nat.card_pos]

end OrdinaryPair
end Langlands.Ngo
