import Langlands.Global.SimilitudeLocalNormMultiplierProduct
import Langlands.Global.SimilitudeLocalSplitTraceHaar
import Langlands.Global.SimilitudeLocalTraceExponential

/-! # Finite-place trace volumes on split similitude charts -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Metric Module NumberField Set
open Langlands.Algebra Langlands.Global
open Langlands.HarmonicAnalysis.UnitConjugation
open scoped ENNReal Pointwise TensorProduct Topology Langlands.Shimura.AlgebraInvolution

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B]
  (v : Global.FinitePlace ℚ)

local notation "K" => FiniteCompletion ℚ v
local notation "A" => K ⊗[ℚ] B

private local instance : TopologicalSpace A := moduleTopology K A
private local instance (P : Submodule K A) : MeasurableSpace P := borel P
private local instance (P : Submodule K A) : BorelSpace P := ⟨rfl⟩

/-- The trace measure of the part of an ambient set in a scalar-extended rational subspace. -/
def localSubspaceTraceVolume (P : Submodule ℚ B)
    (hP : ((regularTraceForm ℚ B).restrict P).Nondegenerate) (U : Set A) : ℝ≥0∞ :=
  localSubspaceTraceHaar v P hP (Subtype.val ⁻¹' U)

/-- The trace volume depends only on the rational subspace and the ambient set. -/
theorem localSubspaceTraceVolume_congr {P Q : Submodule ℚ B} (h : P = Q)
    (hP : ((regularTraceForm ℚ B).restrict P).Nondegenerate)
    (hQ : ((regularTraceForm ℚ B).restrict Q).Nondegenerate) (U : Set A) :
    localSubspaceTraceVolume v P hP U = localSubspaceTraceVolume v Q hQ U := by
  subst Q
  rfl

section Exponential

private local instance : Algebra ℚ K := inferInstance
private local instance : Algebra K A := inferInstance
private local instance : NontriviallyNormedField K := completionNormedField v
private local instance : CharZero K := Algebra.charZero_of_charZero ℚ K
private local instance : NormedRing A := leftRegularNormedRing (finBasis K A)
private local instance : NormedAlgebra K A := leftRegularNormedAlgebra (finBasis K A)
private local instance : IsUltrametricDist A := leftRegularNormedRing_ultrametric (finBasis K A)
private local instance : LocallyCompactSpace K :=
  AdelicSpaceLevelTopologyProof.finiteCompletion_locallyCompactSpace ℚ v
private local instance : ProperSpace K :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
private local instance : SecondCountableTopology K := finiteCompletion_secondCountableTopology ℚ v

attribute [local instance 2000] LieRing.ofAssociativeRing

variable (σ : AlgebraInvolution ℚ B)

local notation "L" s:max => AlgebraInvolution.similitudeLieAlgebra (AlgebraInvolution.baseChange s K)
local notation "G" s:max => AlgebraInvolution.similitudes (AlgebraInvolution.baseChange s K)
local notation "Z" s:max => AlgebraInvolution.rationalCentralSimilitudeLie s
local notation "S" s:max => AlgebraInvolution.rationalSpecialUnitaryLie s
local notation "D" s:max r:max => closedBall (0 : L s) r

private local instance (s : AlgebraInvolution ℚ B) : MeasurableSpace (L s) := borel _
private local instance (s : AlgebraInvolution ℚ B) : BorelSpace (L s) := ⟨rfl⟩
private local instance (s : AlgebraInvolution ℚ B) : MeasurableSpace (G s) := borel _
private local instance (s : AlgebraInvolution ℚ B) : BorelSpace (G s) := ⟨rfl⟩

variable [Nontrivial B] [IsSimpleRing B]

/-- The group volume of a split chart is the product of the additive trace
volumes of the central and special unitary Lie balls. -/
theorem measure_localTraceExponential_split {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (e : D σ r ≃ₜ (σ.baseChange K).normSimilitudeCongruence hr.le hr₁)
    (he : (σ.baseChange K).IsSimilitudeExponentialHaarChart hr hr₁ e
        (σ.localLieTraceHaar v) (σ.localSimilitudeTraceHaar v)) :
    let τ := σ.baseChange K
    let U : Set (L σ) := τ.similitudeLieSubmoduleBall ((S σ).baseChange K) hr
    let C : Set (L σ) := τ.similitudeLieSubmoduleBall ((Z σ).baseChange K) hr
    σ.localSimilitudeTraceHaar v (τ.similitudeLieChartImage hr hr₁ e (U + C)) =
      localSubspaceTraceVolume v (Z σ) σ.rationalCentralSimilitudeTraceForm_nondegenerate
        (closedBall (0 : A) r) *
      localSubspaceTraceVolume v (S σ) σ.rationalSpecialUnitaryLieTraceForm_nondegenerate
        (closedBall (0 : A) r) := by
  intro τ U C
  let Zd := (Z σ).baseChange K
  let Sd := (S σ).baseChange K
  let l := σ.similitudeLieSumEquiv K
  let P := closedBall (0 : Zd) r ×ˢ closedBall (0 : Sd) r
  let : SecondCountableTopology A :=
    ((coordinateEquiv K (finBasis ℚ B)).toHomeomorph.isEmbedding).secondCountableTopology
  let : SecondCountableTopology Zd := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology Sd := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : ProperSpace A := FiniteDimensional.proper K A
  let : ProperSpace Sd := FiniteDimensional.proper K Sd
  let μZ := localSubspaceTraceHaar v (Z σ) σ.rationalCentralSimilitudeTraceForm_nondegenerate
  let μS := localSubspaceTraceHaar v (S σ) σ.rationalSpecialUnitaryLieTraceForm_nondegenerate
  let : μS.IsAddHaarMeasure := (localSubspaceTraceHaar_spec v (S σ) _).1
  have hP : U + C = l '' P :=
    τ.similitudeLieSubmoduleBall_add_eq l (σ.coe_similitudeLieSumEquiv K) hr
  let l' := l.toContinuousLinearEquiv
  have hUm : MeasurableSet (U + C) := by
    rw [hP]
    exact l'.toHomeomorph.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
      (isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet)
  have hUD : U + C ⊆ D σ r := by
    intro x hx
    obtain ⟨u, hu, z, hz, rfl⟩ := Set.mem_add.mp hx
    have hu' := (τ.mem_similitudeLieSubmoduleBall hr).mp hu
    have hz' := (τ.mem_similitudeLieSubmoduleBall hr).mp hz
    rw [mem_closedBall, dist_zero_right] at hu' hz' ⊢
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu'.2 hz'.2)
  have hvol := τ.measure_similitudeLieChartImage hr hr₁ e
    (σ.localLieTraceHaar v) (σ.localSimilitudeTraceHaar v) 1
    (by simpa only [one_smul] using he.2) hUm hUD
  rw [ENNReal.coe_one, one_mul, σ.localLieTraceHaar_eq_map_prod v, hP] at hvol
  have hlm : Measurable l := l'.continuous.measurable
  have him : MeasurableSet (l '' P) := hP ▸ hUm
  rw [map_apply hlm him, preimage_image_eq _ l.injective] at hvol
  change σ.localSimilitudeTraceHaar v _ = (μZ.prod μS) P at hvol
  rw [show P = closedBall (0 : Zd) r ×ˢ closedBall (0 : Sd) r from rfl, prod_prod] at hvol
  rw [hP]
  exact hvol

end Exponential

end Langlands.Shimura.AlgebraInvolution
