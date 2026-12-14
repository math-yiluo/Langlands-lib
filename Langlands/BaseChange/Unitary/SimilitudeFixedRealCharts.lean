import Langlands.BaseChange.Unitary.SimilitudeArchimedeanChartsAtLevels
import Langlands.BaseChange.Unitary.SimilitudeSectorRecombination

/-! # Real coordinates and scalar Haar measures under finite level changes -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 2200000

set_option synthInstance.maxHeartbeats 260000
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory MeasureTheory Module NumberField _root_.Algebra
open scoped CategoryTheory.MonObj NNReal NumberField TensorProduct

namespace Langlands.BaseChange.Unitary

open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme Langlands.Shimura

private local instance (k : Type) [Field k] [NumberField k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffine G.X.left] : MeasurableSpace (InfiniteAdelicGroupPoints k G) := borel _
private local instance (k : Type) [Field k] [NumberField k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffine G.X.left] : BorelSpace (InfiniteAdelicGroupPoints k G) := ⟨rfl⟩

private local instance (n : ℕ) : MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ) := borel _
private local instance (n : ℕ) : BorelSpace (Matrix.unitaryGroup (Fin n) ℂ) := ⟨rfl⟩

private local instance (n : ℕ) : SecondCountableTopology (Matrix.unitaryGroup (Fin n) ℂ) :=
  letI : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  TopologicalSpace.Subtype.secondCountableTopology _

open private chartWithProductHaar from Langlands.BaseChange.Unitary.SimilitudeArchimedeanChartsAtLevels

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

private local instance : IsAffine (H).X.left := by
  let := AffineWeil.unitBaseChange_isAffine k L G
  exact Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_isAffine k L
    (AffineWeil.unitBaseChange k L G).X
private local instance : LocallyOfFiniteType (H).X.hom :=
  let _ := AffineWeil.unitBaseChange_isAffine k L G
  let _ := AffineWeil.unitBaseChange_locallyOfFiniteType k L G
  Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_locallyOfFiniteType k L
    (AffineWeil.unitBaseChange k L G).X

variable {S : Finset (Langlands.Global.FinitePlace k)}

/-- These charts use fixed real coordinates and the scalar measures determined
by the infinite Haar measures. The torus maps may depend on the finite level. -/
structure FixedRealCharts (U : SimilitudeTensorLevel k G S) (W : SimilitudeTensorLevel k H S)
    (a : SimilitudeGlobalArchimedeanCharts D) : Prop where
  lower : a.base.AtLevel U
  upper : a.extension.AtLevel W
  baseCoord : a.base.coordinates = similitudeBaseRealCoordinates D
  extCoord : a.extension.coordinates = similitudeRestrictedRealCoordinates D

theorem exists_fixedRealCharts (U : SimilitudeTensorLevel k G S) (W : SimilitudeTensorLevel k H S) : ∃ a : SimilitudeGlobalArchimedeanCharts D,
    FixedRealCharts D U W a := by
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
  refine ⟨charts, ⟨A.property, ?_⟩, ⟨B'.property, ?_⟩, rfl, rfl⟩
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


/-- Transfer in the fixed real coordinates survives changes of finite levels
that preserve both infinite Haar measures. -/
theorem FixedRealCharts.transfer (U : SimilitudeTensorLevel k G S) (W : SimilitudeTensorLevel k H S)
    {S' : Finset (Langlands.Global.FinitePlace k)}
    {U' : SimilitudeTensorLevel k G S'} {W' : SimilitudeTensorLevel k H S'}
    {a b : SimilitudeGlobalArchimedeanCharts D} (ha : FixedRealCharts D U W a)
    (hb : FixedRealCharts D U' W' b)
    (hU : U'.infiniteMeasure = U.infiniteMeasure) (hW : W'.infiniteMeasure = W.infiniteMeasure)
    {f φ} (hs : SimilitudeScalarTransfer a f φ) : SimilitudeScalarTransfer b f φ := by
  obtain ⟨p, h, h', hf, hφ, hpush⟩ := hs
  refine ⟨p, h, h', ?_, ?_, fun q => ?_⟩
  · rw [hf]
    refine DFunLike.ext _ _ fun x => ?_
    rw [similitudeChartTensor_apply, similitudeChartTensor_apply, ha.baseCoord, hb.baseCoord]
  · rw [hφ]
    refine DFunLike.ext _ _ fun x => ?_
    rw [similitudeChartTensor_apply, similitudeChartTensor_apply, ha.extCoord, hb.extCoord]
  · let := a.base.measureCompactProbability
    let := a.extension.measureCompactProbability
    let := b.base.measureCompactProbability
    let := b.extension.measureCompactProbability
    have he := ha.lower.1
    have he' := ha.upper.1
    rw [ha.baseCoord, ← hb.baseCoord, ← hU, hb.lower.1] at he
    rw [ha.extCoord, ← hb.extCoord, ← hW, hb.upper.1] at he'
    have h1 := congrArg Measure.fst he
    have h2 := congrArg Measure.fst he'
    simp only [Measure.fst_prod] at h1 h2
    rw [h1, h2]
    exact hpush q

end Langlands.BaseChange.Unitary
