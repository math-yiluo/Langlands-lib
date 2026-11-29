import Langlands.Global.AdelicNestedSplitHaarCoordinates
import Langlands.Global.AdelicIntrinsicParabolicHalfModulus
import Langlands.Global.AdelicRelativeSplitIntegral
import Langlands.Global.AdelicWeakConstantTermHalfModulusProof

/-! # The relative split density in successive Levi coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints PositiveRealTorus
  AdelicGroupPoints.ParabolicIwasawaMeasure

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

section SplitCoordinates

variable (J : StandardIndex F G fam.i fam.ν)

local notation "X" => (fam.relativeSimpleRoots J → ℝ)
set_option quotPrecheck false in
local notation "b" => (fam.relativeSplitCoordinatesEquiv J).symm

/-- The parabolic inverse-modulus density in relative coroot coordinates. -/
def relativeSplitCoordinateDensity (x : X) : ℝ≥0∞ :=
  relativePositiveDensity (fam.p J) (fam.l J) (fam.a J) (b x)

theorem measurable_relativeSplitCoordinateDensity :
    Measurable (fam.relativeSplitCoordinateDensity J) :=
  ENNReal.measurable_ofReal.comp ((continuous_inverseModulus (fam.l J)).measurable.comp
    ((positivePointMap F (fam.M J) (fam.A J) (fam.a J)).continuous.measurable.comp
      (measurable_subtype_coe.comp (fam.relativeSplitCoordinatesEquiv J).symm.continuous.measurable)))

theorem relativeSplitCoordinateDensity_ne_top (x : X) : fam.relativeSplitCoordinateDensity J x ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- The parabolic lift of a split coordinate maps to its ambient split point. -/
theorem map_relativeParabolicSplitPoint (x : X) :
    map F (fam.P J) G (fam.p J) (fam.relativeParabolicSplitPoint J (b x)) =
      fam.relativeSplitAdelicPoint J x := by
  rw [relativeParabolicSplitPoint, ← map_comp_apply_of_hom]
  rfl

@[simp]
theorem relativeSplitAdelicPoint_zero : fam.relativeSplitAdelicPoint J 0 = 1 := by
  let e := (fam.relativeCorootHaar J).choose
  have h : b 0 = 1 := (fam.relativeSplitCoordinatesEquiv J).injective (by
    rw [(fam.relativeSplitCoordinatesEquiv J).apply_symm_apply]
    change 0 = (e 1).toAdd
    rw [map_one]
    rfl)
  simp [relativeSplitAdelicPoint, h]

end SplitCoordinates

section Nested

variable {I Q : StandardIndex F G fam.i fam.ν} (hIQ : I ≤ Q)

local notation "M" => fam.M Q
local notation "j" => (fam.l Q ≫ fam.p Q)
local instance : IsAffineHom (fam.M Q).X.hom := (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
local notation "low" => fam.intrinsicStandardFamily Q
local notation "L" => fam.intrinsicStandardIndex Q I hIQ
local notation "X" => (fam.relativeSimpleRoots Q → ℝ)
set_option quotPrecheck false in
local notation "Y" => ((low).relativeSimpleRoots L → ℝ)
set_option quotPrecheck false in
local notation "aI" => (fam.relativeSplitCoordinatesEquiv I).symm
set_option quotPrecheck false in
local notation "aQ" => (fam.relativeSplitCoordinatesEquiv Q).symm
set_option quotPrecheck false in
local notation "aL" => ((low).relativeSplitCoordinatesEquiv L).symm
local notation "pI" => fun x => fam.relativeParabolicSplitPoint I (aI x)
local notation "pQ" => fun x => fam.relativeParabolicSplitPoint Q (aQ x)
set_option quotPrecheck false in
local notation "pL" => fun x => (low).relativeParabolicSplitPoint L (aL x)
local notation "addX" => fam.nestedRelativeSplitAdd hIQ

include hIQ in
private theorem halfModulus_outer (x : X) :
    fam.halfModulus I (pI (addX (x, 0))) = fam.halfModulus Q (pQ x) := by
  have he : map F (fam.P I) G (fam.p I) (pI (addX (x, 0))) = map F (fam.P Q) G (fam.p Q) (pQ x) := by
    rw [fam.map_relativeParabolicSplitPoint, fam.map_relativeParabolicSplitPoint,
      (fam.nestedSplitHaarCoordinates hIQ).2.2 (x, 0)]
    simp only [relativeSplitAdelicPoint_zero, map_one, mul_one]
  exact standardNestedHalfModulusCompatibility F G fam I Q hIQ
    ⟨pQ x, fam.relativeParabolicSplitPoint_mem Q _⟩
    ⟨pI (addX (x, 0)), fam.relativeParabolicSplitPoint_mem I _⟩ he

private theorem halfModulus_intrinsic (y : Y) :
    fam.halfModulus I (pI (addX (0, y))) = (low).halfModulus L (pL y) := by
  let v := map F ((low).P L) M ((low).p L) (pL y)
  have hv : v ∈ normOneSubgroup F M := by
    dsimp only [v]
    rw [(low).map_relativeParabolicSplitPoint]
    exact (aL y).property
  have he : map F (fam.P I) G (fam.p I) (pI (addX (0, y))) = map F M G j v := by
    rw [fam.map_relativeParabolicSplitPoint, (fam.nestedSplitHaarCoordinates hIQ).2.2 (0, y)]
    dsimp only [Prod.fst, Prod.snd, v]
    rw [relativeSplitAdelicPoint_zero, one_mul, (low).map_relativeParabolicSplitPoint]
  have hQ : fam.halfModulus Q (map F M (fam.P Q) (fam.l Q) v) = 1 :=
    InducedInnerProductIntegrable.parameterPower_map_of_mem_normOne _ _ hv
  have h := fam.nestedIntrinsicHalfModulus hIQ (pI (addX (0, y)))
    (map F M (fam.P Q) (fam.l Q) v) (pL y) (by rwa [← map_comp_apply_of_hom]) he
  rwa [hQ, one_mul] at h

private theorem nestedSplitLift_mul (x : X) (y : Y) :
    pI (addX (x, y)) = pI (addX (x, 0)) * pI (addX (0, y)) := by
  apply (isClosedEmbedding_map_of_isClosedSubgroup F (fam.p I)
    (fam.isCompatible I).parabolic.isClosedSubgroup).injective
  rw [map_mul]
  rw [fam.map_relativeParabolicSplitPoint, fam.map_relativeParabolicSplitPoint,
    fam.map_relativeParabolicSplitPoint, (fam.nestedSplitHaarCoordinates hIQ).2.2 (x, y),
    (fam.nestedSplitHaarCoordinates hIQ).2.2 (x, 0), (fam.nestedSplitHaarCoordinates hIQ).2.2 (0, y)]
  simp only [relativeSplitAdelicPoint_zero, map_one, one_mul, mul_one]

/-- The ambient split density at the sum equals the product of the outer and
intrinsic split densities. -/
def NestedSplitDensityStatement : Prop :=
  ∀ (x : X) (y : Y), fam.relativeSplitCoordinateDensity I (addX (x, y)) =
    fam.relativeSplitCoordinateDensity Q x * (low).relativeSplitCoordinateDensity L y

set_option maxHeartbeats 1700000 in
theorem nestedSplitDensity : fam.NestedSplitDensityStatement hIQ := by
  intro x y
  apply (ENNReal.toReal_eq_toReal_iff' (fam.relativeSplitCoordinateDensity_ne_top I _)
    (ENNReal.mul_ne_top (fam.relativeSplitCoordinateDensity_ne_top Q x)
      ((low).relativeSplitCoordinateDensity_ne_top L y))).mp
  rw [ENNReal.toReal_mul]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul]
  change (((relativePositiveDensity (fam.p I) (fam.l I) (fam.a I) (aI (addX (x, y)))).toReal : ℂ)) =
    ((relativePositiveDensity (fam.p Q) (fam.l Q) (fam.a Q) (aQ x)).toReal : ℂ) *
      ((relativePositiveDensity ((low).p L) ((low).l L) ((low).a L) (aL y)).toReal : ℂ)
  have hlift := fam.nestedSplitLift_mul hIQ x y
  have houter := fam.halfModulus_outer hIQ x
  have hinner := fam.halfModulus_intrinsic hIQ y
  have hmul : fam.halfModulus I (pI (addX (x, 0)) * pI (addX (0, y))) =
      fam.halfModulus I (pI (addX (x, 0))) * fam.halfModulus I (pI (addX (0, y))) :=
    InducedInnerProductIntegrable.parameterPower_mul _ _ _
  dsimp only at hlift houter hinner hmul
  rw [fam.relativePositiveDensity_toReal I, fam.relativePositiveDensity_toReal Q,
    (low).relativePositiveDensity_toReal L, hlift, hmul, houter, hinner, mul_pow, mul_inv_rev, mul_comm]

end Nested
end Langlands.Global.StandardParabolicFamily
