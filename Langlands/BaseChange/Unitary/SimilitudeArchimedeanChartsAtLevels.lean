import Langlands.BaseChange.Unitary.SimilitudeArchimedeanChartsAtLevelsStatement
import Langlands.BaseChange.Unitary.SimilitudeLevelScalarKernel
import Langlands.BaseChange.Unitary.SimilitudeScalarTorusNorm
import Langlands.Group.StarPolarIwasawa

/-! # Compatible real charts at arbitrary finite tensor levels -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

open AlgebraicGeometry CategoryTheory MeasureTheory Module NumberField _root_.Algebra
open scoped CategoryTheory.MonObj NNReal NumberField TensorProduct

namespace Langlands.BaseChange.Unitary

open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme Langlands.Shimura

local instance (k : Type) [Field k] [NumberField k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffine G.X.left] : MeasurableSpace (InfiniteAdelicGroupPoints k G) := borel _
local instance (k : Type) [Field k] [NumberField k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffine G.X.left] : BorelSpace (InfiniteAdelicGroupPoints k G) := ⟨rfl⟩

local instance (n : ℕ) : MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ) := borel _
local instance (n : ℕ) : BorelSpace (Matrix.unitaryGroup (Fin n) ℂ) := ⟨rfl⟩

local instance (n : ℕ) : SecondCountableTopology (Matrix.unitaryGroup (Fin n) ℂ) :=
  letI : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  TopologicalSpace.Subtype.secondCountableTopology _

local instance (n : ℕ) : CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) :=
  isCompact_iff_compactSpace.mp Langlands.Group.StarPolarCyclic.isCompact_unitaryGroup

local instance : BorelSpace ℝ≥0ˣ := by
  constructor
  change MeasurableSpace.comap (Units.val : ℝ≥0ˣ → ℝ≥0) inferInstance = borel ℝ≥0ˣ
  rw [BorelSpace.measurable_eq (α := ℝ≥0)]
  exact borel_comap.symm.trans (congrArg (fun t => @borel ℝ≥0ˣ t)
    Units.isEmbedding_val₀.isInducing.eq_induced.symm)

local instance : SecondCountableTopology ℝ≥0ˣ :=
  (Units.isEmbedding_val₀ : Topology.IsEmbedding (Units.val : ℝ≥0ˣ → ℝ≥0)).secondCountableTopology

local instance : LocallyCompactSpace ℝ≥0ˣ := by
  let e := Nonneg.unitsHomeomorphPos ℝ
  let : LocallyCompactSpace { r : ℝ // 0 < r } :=
    (isOpen_Ioi (a := (0 : ℝ))).locallyCompactSpace
  exact e.isOpenEmbedding.locallyCompactSpace

section Chart

variable {k I : Type} [Field k] [NumberField k] [Fintype I] [Nonempty I]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {n : ℕ}

local notation "T" => Gm (Spec (CommRingCat.of k))

private def chartWithProductHaar (i : (T).toGrp ⟶ G)
    (coord : InfiniteAdelicGroupPoints k G ≃ₜ*
      (SimilitudeArchScalars I × SimilitudeArchCompact I n))
    (diagonal : Set.range (fun a => coord (infinite k G (positivePointMap k G T i a))) =
      Set.range (fun r : ℝ≥0ˣ => ((fun _ : I => r), (1 : SimilitudeArchCompact I n))))
    (basis : Basis (Fin (Fintype.card I - 1)) ℝ (SimilitudeScalarLogHyperplane I))
    (infiniteMeasure : Measure (InfiniteAdelicGroupPoints k G)) [infiniteMeasure.IsHaarMeasure] :
    {a : SimilitudeArchimedeanChart i I n //
      Measure.map coord infiniteMeasure = a.measureScalar.prod a.measureCompact} := by
  let ρ : Measure (SimilitudeArchScalars I) := Measure.haar
  let ν := similitudeProbabilityHaar (SimilitudeArchCompact I n)
  let : ρ.IsHaarMeasure := by dsimp only [ρ]; infer_instance
  let : ν.IsHaarMeasure := by dsimp only [ν]; infer_instance
  let : IsProbabilityMeasure ν := by dsimp only [ν]; infer_instance
  let transported := Measure.map coord infiniteMeasure
  let : transported.IsHaarMeasure := coord.isHaarMeasure_map infiniteMeasure
  let : (ρ.prod ν).IsHaarMeasure := inferInstance
  let c := Measure.haarScalarFactor transported (ρ.prod ν)
  have hc : c ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure transported (ρ.prod ν)).ne'
  refine ⟨{
    coordinates := coord
    diagonal := diagonal
    torus := similitudeScalarTorus basis
    torusSurjective := similitudeScalarTorus_surjective basis
    measureScalar := c • ρ
    measureScalarHaar := Measure.IsHaarMeasure.nnreal_smul ρ hc
    measureCompact := ν
    measureCompactHaar := inferInstance
    measureCompactProbability := inferInstance
    measureTorus := similitudeProbabilityHaar _
    measureTorusHaar := inferInstance
    measureTorusProbability := inferInstance }, ?_⟩
  change transported = (c • ρ).prod ν
  rw [Measure.prod_smul_left]
  exact Measure.isMulLeftInvariant_eq_smul transported (ρ.prod ν)

end Chart

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "I" => NumberField.InfinitePlace k
local notation "G" => globalSimilitudeGroup D.basis D.involution.involution
local notation "H" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "iG" => AlgebraInvolution.SchemeModel.scalarTorus D.basis D.involution.involution
local notation "iH" => restrictedScalarTorus D.basis D.involution.involution L

/-- Every pair of finite tensor levels admits the two compatible real charts. -/
theorem similitudeArchimedeanChartsAtLevels : SimilitudeArchimedeanChartsAtLevels D := by
  intro S U W
  let e (v : I) := (D.realSplit v).choose
  let : IsTotallyReal L := isTotallyReal_of_splitInfinitePlaces e
  let : NeZero l := ⟨D.cyclic.pos.ne'⟩
  let cBase := similitudeBaseScalarIdeles iG
  let cUpper := similitudeRestrictedScalarIdeles L iG
  obtain ⟨a, ha, hp⟩ := exists_principalIntegerUnit_pow_mem k (U.scalarOpenSubgroup cBase)
  obtain ⟨b, hb, hq⟩ := exists_principalIntegerUnit_pow_mem L (W.scalarOpenSubgroup cUpper)
  have hUpper (u : (𝓞 L)ˣ) : u ^ (a * b) ∈ totallyPositiveIntegerUnits L ∧
      principalIntegerUnit L (u ^ (a * b)) ∈ W.scalarOpenSubgroup cUpper := by
    rw [Nat.mul_comm a b, pow_mul]
    refine ⟨(totallyPositiveIntegerUnits L).pow_mem (hq u).1 _, ?_⟩
    rw [map_pow]
    exact (W.scalarOpenSubgroup cUpper).toSubgroup.pow_mem (hq u).2 _
  let bBase := similitudeScaledUnitLogBasis (Equiv.refl I) a ha
  let bUpper := similitudeScaledUnitLogBasis (splitInfinitePlaceEquiv e) (a * b) (mul_ne_zero ha hb)
  obtain ⟨m, hm⟩ := exists_similitudeScaledUnitLogNormMatrix e a b ha hb
  let : U.infiniteMeasure.IsHaarMeasure := U.infiniteHaar
  let : W.infiniteMeasure.IsHaarMeasure := W.infiniteHaar
  let A := chartWithProductHaar iG (similitudeBaseRealCoordinates D)
    (similitudeBaseRealCoordinates_diagonal D) bBase U.infiniteMeasure
  let B' := chartWithProductHaar iH (similitudeRestrictedRealCoordinates D)
    (similitudeRestrictedRealCoordinates_diagonal D) bUpper W.infiniteMeasure
  let charts : SimilitudeGlobalArchimedeanCharts D := {
    base := A.val
    extension := B'.val
    diagonalUnit := similitudeRestrictedRealCoordinates_unit D
    cyclicAction := similitudeRestrictedRealCoordinates_cyclic D
    torusNorm := similitudeScalarTorusNorm m
    torusNorm_surjective := similitudeScalarTorusNorm_surjective bBase bUpper m hm
    torusNorm_compatible := similitudeScalarTorusNorm_compatible bBase bUpper m hm
    torusNorm_haar := similitudeScalarTorusNorm_haar bBase bUpper m hm }
  refine ⟨charts, ⟨A.property, ?_⟩, ⟨B'.property, ?_⟩⟩
  · intro x hx
    exact similitudeLevelScalarKernel iG U cBase (Equiv.refl I)
      (similitudeBaseRealCoordinates D) (similitudeBaseRealCoordinates_diagonal D)
      (fun u => ⟨_, (similitudeBaseScalarIdeles_diagonalUnits iG (integerUnitToField k u)).symm⟩)
      (similitudeBaseRealCoordinates_principalIntegerUnit D) a ha hp x hx
  · intro x hx
    exact similitudeLevelScalarKernel iH W cUpper (splitInfinitePlaceEquiv e)
      (similitudeRestrictedRealCoordinates D) (similitudeRestrictedRealCoordinates_diagonal D)
      (fun u => similitudeRestrictedScalarIdeles_diagonalUnits L iG (integerUnitToField L u))
      (similitudeRestrictedRealCoordinates_principalIntegerUnit D) (a * b) (mul_ne_zero ha hb) hUpper x hx

end Langlands.BaseChange.Unitary
