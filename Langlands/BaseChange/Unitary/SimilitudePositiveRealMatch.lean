import Langlands.BaseChange.Unitary.SimilitudeMatchingArchimedeanTests
import Langlands.BaseChange.Unitary.SimilitudePositiveRealFactor
import Mathlib.Topology.UrysohnsLemma

/-! # Matching real factors with a prescribed point of positivity -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 3000

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField _root_.Algebra
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Shimura
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.BaseChange.Unitary
open Langlands.QuotientIntegration
open private isOpenQuotientMap_of_surj integral_selfConvolution_pushforward from
  Langlands.BaseChange.Unitary.SimilitudeScalarTestPair
open private integral_chartTensor_norm from Langlands.BaseChange.Unitary.SimilitudeMatchingArchimedeanTests

private theorem exists_positive_selfConvolution {X : Type} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (vol : Measure X) [vol.IsHaarMeasure] (x : X) :
    ∃ h : C_c(X, ℂ), (∀ y, 0 ≤ (compactlySupportedMulConvolution vol h h y).re) ∧
      0 < (compactlySupportedMulConvolution vol h h x).re := by
  obtain ⟨u, hu, hc, _, hr⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (show IsCompact ({1, x} : Set X) from ((Set.finite_singleton x).insert 1).isCompact)
    isOpen_univ (Set.subset_univ _)
  let h : C_c(X, ℂ) := ⟨⟨Complex.ofReal ∘ u, Complex.continuous_ofReal.comp u.continuous⟩,
    HasCompactSupport.comp_left (f := ⇑u) hc Complex.ofReal_zero⟩
  have he (z : X) : (compactlySupportedMulConvolution vol h h z).re =
      ∫ y, u y * u (y⁻¹ * z) ∂vol := by
    change (∫ y, (u y : ℂ) * (u (y⁻¹ * z) : ℂ) ∂vol).re = _
    simp_rw [← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re]
  refine ⟨h, fun z => ?_, ?_⟩
  · rw [he]
    exact integral_nonneg fun y => mul_nonneg (hr y).1 (hr _).1
  · rw [he]
    have hcont : Continuous fun y => u y * u (y⁻¹ * x) :=
      u.continuous.mul (u.continuous.comp (continuous_id.inv.mul continuous_const))
    have hs : HasCompactSupport (fun y => u y * u (y⁻¹ * x)) :=
      HasCompactSupport.mul_right (f := ⇑u) (f' := fun y => u (y⁻¹ * x)) hc
    refine integral_pos_of_integrable_nonneg_nonzero (x := 1) hcont
      (hcont.integrable_of_hasCompactSupport hs) (fun y => mul_nonneg (hr y).1 (hr _).1) ?_
    have h1 : u 1 = 1 := hu (by simp)
    have hx : u x = 1 := hu (by simp)
    simp [h1, hx]

/-- The trivial type at every compact factor and the trivial scalar character. -/
def SimilitudeArchimedeanSector.trivial (J : Type) [Fintype J] (r : ℕ) :
    SimilitudeArchimedeanSector J r where
  dimension _ := 1
  dimension_pos _ := Nat.one_pos
  compactType _ := Representation.trivial _ _ _
  continuousType _ _ _ := continuous_const
  irreducible _ P _ := by
    by_cases h : P = ⊥
    · exact Or.inl h
    right
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    apply top_unique
    rw [← (finrank_eq_one_iff_of_nonzero x hx0).mp (by simp : Module.finrank ℂ (Fin 1 → ℂ) = 1)]
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  character := 1

theorem SimilitudeArchimedeanSector.trivial_compactProjector {J : Type} [Fintype J] {r : ℕ}
    (z : SimilitudeArchCompact J r) :
    (SimilitudeArchimedeanSector.trivial J r).compactProjector z = 1 := by
  unfold compactProjector
  apply Finset.prod_eq_one
  intro v _
  change ((1 : ℕ) : ℂ) * star (LinearMap.trace ℂ (Fin 1 → ℂ) 1) = 1
  simp [LinearMap.trace_one]


variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "G" => globalSimilitudeGroup D.basis D.involution.involution
local notation "H" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus
  D.basis D.involution.involution
local notation "iH" => restrictedScalarTorus D.basis D.involution.involution L
local notation "I" => NumberField.InfinitePlace k
local notation "Scalars" => SimilitudeArchScalars I
local notation "CompactFactors" => SimilitudeArchCompact I n
local notation "ScalarsExt" => SimilitudeArchScalars (I × Fin l)
local notation "CompactFactorsExt" => SimilitudeArchCompact (I × Fin l) n
local notation "G∞" => InfiniteAdelicGroupPoints k G

variable {S : Finset (Langlands.Global.FinitePlace k)}

local notation "BaseLevel" => SimilitudeArchimedeanChart.AtLevel
  (k := k) («G» := G) (i := iG) («I» := I) (n := n) («S» := S)
local notation "ExtensionLevel" => SimilitudeArchimedeanChart.AtLevel
  (k := k) («G» := H) (i := iH) («I» := I × Fin l) (n := n) («S» := S)

/-- Replace only the real components by matched tests, making the base scalar
test positive at a chosen point while keeping both convolution presentations. -/
theorem exists_similitudePositiveRealMatch
    {U : SimilitudeTensorLevel k G S} {W : SimilitudeTensorLevel k H S}
    (a : SimilitudeGlobalArchimedeanCharts D)
    (ha : BaseLevel a.base U) (ha' : ExtensionLevel a.extension W)
    (f : SimilitudeTensorTest k G U) (φ : SimilitudeTensorTest k H W) (x : G∞) :
    ∃ (f' : SimilitudeTensorTest k G U) (φ' : SimilitudeTensorTest k H W),
      f'.atFinite = f.atFinite ∧ φ'.atFinite = φ.atFinite ∧
      SimilitudeArchimedeanMatch D a f' φ' ∧ SimilitudePositiveRealFactor a.base x f'.arch := by
  let := a.base.measureScalarHaar
  let := a.extension.measureScalarHaar
  let : NeZero l := ⟨D.cyclic.pos.ne'⟩
  let N := similitudeArchScalarNormHom I l
  have hN := similitudeArchScalarNormHom_surjective I (l := l)
  obtain ⟨Q, hsurj, hQ⟩ := exists_haarTestPushforward N a.extension.measureScalar a.base.measureScalar
    (isOpenQuotientMap_of_surj N hN).isOpenMap hN
  obtain ⟨u, hu, hx⟩ := exists_positive_selfConvolution a.base.measureScalar (a.base.coordinates x).1
  obtain ⟨u', he⟩ := hsurj u
  have hp (q : C(Scalars, ℂ)) : (∫ y, u' y * q (N y) ∂a.extension.measureScalar) =
      ∫ y, u y * q y ∂a.base.measureScalar := by rw [← hQ u' q, he]
  let h := compactlySupportedMulConvolution a.base.measureScalar u u
  let h' := compactlySupportedMulConvolution a.extension.measureScalar u' u'
  let p := SimilitudeArchimedeanSector.trivial I n
  let p' := p.repeatTypes (l := l) 1
  let f' := f.withArchSelfConvolution (similitudeChartTensor a.base h p)
    (similitudeChartTensor a.base u p) (similitudeChartTensor_selfConvolution a.base ha u p)
  let φ' := φ.withArchSelfConvolution (similitudeChartTensor a.extension h' p')
    (similitudeChartTensor a.extension u' p') (similitudeChartTensor_selfConvolution a.extension ha' u' p')
  refine ⟨f', φ', rfl, rfl, ?_, ?_⟩
  · intro q _
    exact integral_chartTensor_norm D a ha ha' h h' p 1
      (fun r => (integral_selfConvolution_pushforward N u' u hp r).symm) q
  · have hf (y : G∞) : f'.arch y = h (a.base.coordinates y).1 := by
      change similitudeChartTensor a.base h (SimilitudeArchimedeanSector.trivial I n) y = _
      rw [similitudeChartTensor_apply, SimilitudeArchimedeanSector.trivial_compactProjector, mul_one]
    exact ⟨fun y z hy => by rw [hf, hf, hy], fun y => by rw [hf]; exact hu _, by rw [hf]; exact hx⟩

end Langlands.BaseChange.Unitary
