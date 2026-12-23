import Langlands.Endoscopy.CoTempered.MixedValuations
import Langlands.Endoscopy.CoTempered.StrictReorder
import Langlands.Geometry.Building.CocharacterUniformizerEvaluation

/-! # Valuations on rational Levi points and split-component tests -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.Valuations
open Plancherel

universe u
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M P : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left]
  {p : P ⟶ G} {l : M ⟶ P} {a : A.toGrp ⟶ M}
  (r : ParabolicRootPresentation p l a) {b : ℕ+} {k : ℕ}
  (δ : Index b k → rationalCharacters M)

local notation "L₀" => parabolicLeviPointSubgroup p l
local notation "ν₀" => parabolicLeviRationalNormCharacters r

/-- The integer vector for the chosen characters, in the literal Levi subgroup. -/
def orders : L₀ →* _root_.Multiplicative (Index b k → ℤ) where
  toFun x := Multiplicative.ofAdd fun i =>
    (rationalCharacterValuation M ((parabolicLeviPointHomeomorph r).symm x)).toAdd (δ i)
  map_one' := by
    apply Multiplicative.toAdd.injective
    ext i
    simp
  map_mul' := by
    intro x y
    apply Multiplicative.toAdd.injective
    ext i
    simp only [map_mul, toAdd_mul, toAdd_ofAdd, AddMonoidHom.add_apply, Pi.add_apply]

/-- The norm list consists of the absolute values of the same rational
characters, enumerated by the moving blocks followed by the residual ones. -/
def rational : Valuations L₀ b k where
  q := LocalField.residueCardinality F
  positive := lt_trans zero_lt_one (by exact_mod_cast LocalField.residueCardinality_gt_one F)
  rank := b.val + k
  ν i := ν₀ (δ (finSumFinEquiv.symm i))
  continuous i := continuous_parabolicLeviRationalNormCharacters r _
  H := orders r δ
  trivial x hx := by
    apply Multiplicative.toAdd.injective
    ext i
    have hh := (mem_commonNormKernel _ x).mp hx (finSumFinEquiv i)
    rw [Equiv.symm_apply_apply] at hh
    exact (fieldNormUnits_eq_one_iff F _).mp hh

theorem rational_kernel : commonNormKernel ν₀ ≤ commonNormKernel (rational r δ).ν := by
  intro x hx
  exact (mem_commonNormKernel _ x).mpr fun i => (mem_commonNormKernel _ x).mp hx (δ (finSumFinEquiv.symm i))

/-- The determinant valuation at a uniformizer cocharacter is computed
by restricting the algebraic character to the split component. -/
theorem rational_order (y : cocharacterLattice A) (i : Index b k) :
    ((rational r δ).H (parabolicSplitComponentPointHom r
      (CocharacterUniformizer.latticeSection F A (Multiplicative.ofAdd y)))).toAdd i =
    latticePairing A (rationalCharacters.equivCharacterLattice A (characterRestrict a (δ i))) y := by
  let t := CocharacterUniformizer.latticeSection F A (Multiplicative.ofAdd y)
  change (rationalCharacterValuation M ((parabolicLeviPointHomeomorph r).symm
    (parabolicLeviPointHomeomorph r (rationalPoints.map a t)))).toAdd (δ i) = _
  rw [ContinuousMulEquiv.symm_apply_apply, ← rationalCharacterValuation_characterRestrict]
  have he := CocharacterUniformizer.rationalCharacterValuation_latticeSection F A
    (rationalCharacters.equivCharacterLattice A (characterRestrict a (δ i))) y
  rw [AddEquiv.symm_apply_apply] at he
  exact he

variable [Smooth G.X.hom]

/-- The mixed twist in the full rational character family. -/
def onLevi (x : Parameters b k) : unramifiedCharacters ν₀ :=
  let := (isClosed_parabolicLeviPointSubgroup r).locallyCompactSpace
  NormList.includeChar (rational_kernel r δ) ((rational r δ).twist x)

theorem onLevi_ray (x shift : Parameters b k) (j : ℕ) :
    onLevi r δ (j • x + shift) = onLevi r δ x ^ j * onLevi r δ shift :=
  let := (isClosed_parabolicLeviPointSubgroup r).locallyCompactSpace
  (rational r δ).include_ray (rational_kernel r δ) x shift j

theorem onLevi_norm (x : Parameters b k) (y : cocharacterLattice A) :
    ‖((onLevi r δ x).val (parabolicSplitComponentPointHom r
      (CocharacterUniformizer.latticeSection F A (Multiplicative.ofAdd y))) : ℂ)‖ =
      (LocalField.residueCardinality F : ℝ) ^ (-(∑ i, (x i).re *
        (latticePairing A (rationalCharacters.equivCharacterLattice A (characterRestrict a (δ i))) y : ℝ))) := by
  let := (isClosed_parabolicLeviPointSubgroup r).locallyCompactSpace
  have eq := (rational r δ).twist_norm x (parabolicSplitComponentPointHom r
    (CocharacterUniformizer.latticeSection F A (Multiplicative.ofAdd y)))
  simp only [rational_order] at eq
  exact eq

/-- Coefficients of the exponent at a signed block coordinate. -/
def coefficient : Coordinate b k → Index b k → ℤ
  | .pos i => Pi.single (.inl i) 1
  | .neg i => Pi.single (.inl i) (-1)
  | .res j => Pi.single (.inr j) 1
  | .dual j => Pi.single (.inr j) (-1)
  | .zero => 0

theorem sum_coefficient (x : Parameters b k) (c : Coordinate b k) :
    ∑ i, (x i).re * (coefficient c i : ℝ) = (c.weight x).re := by
  cases c <;> simp [coefficient, Coordinate.weight, Pi.single_apply]

/-- A block test for all mixed twists, using only integer restriction
pairings and a signed multiplicity on the cocharacter. -/
theorem block_norm (y : cocharacterLattice A) (c : Coordinate b k) (m : ℤ)
    (pair : ∀ i, latticePairing A (rationalCharacters.equivCharacterLattice A
      (characterRestrict a (δ i))) y = m * coefficient c i) (x : Parameters b k) :
    ‖((onLevi r δ x).val (parabolicSplitComponentPointHom r
      (CocharacterUniformizer.latticeSection F A (Multiplicative.ofAdd y))) : ℂ)‖ =
      (LocalField.residueCardinality F : ℝ) ^ (-((m : ℝ) * (c.weight x).re)) := by
  rw [onLevi_norm, ← sum_coefficient x c, Finset.mul_sum]
  simp only [pair, Int.cast_mul, mul_left_comm]

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.Valuations
