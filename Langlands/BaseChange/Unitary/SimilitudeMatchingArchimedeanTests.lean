import Langlands.BaseChange.Unitary.SimilitudeArchimedeanLevelAction

/-! # Matching real tensor tests with prescribed sectors -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField _root_.Algebra
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Shimura
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.BaseChange.Unitary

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

omit [NumberField k] [IsTotallyReal k] in
private theorem continuous_archCompactNorm :
    Continuous (similitudeArchCompactNorm («I» := I) (n := n) l) := by
  apply continuous_pi
  intro i
  simpa only [similitudeArchCompactNorm, List.map_ofFn, Function.comp_id] using
    (continuous_list_prod (f := fun s : Fin l => fun x : CompactFactorsExt => x (i, s))
      (List.ofFn id) fun s _ => continuous_apply (i, s))

/-- Real scalar transfer and compact projector transfer combine by product integration. -/
private theorem integral_chartTensor_norm
    {U : SimilitudeTensorLevel k G S} {W : SimilitudeTensorLevel k H S}
    (a : SimilitudeGlobalArchimedeanCharts D)
    (ha : BaseLevel a.base U) (ha' : ExtensionLevel a.extension W)
    (h : C_c(Scalars, ℂ)) (h' : C_c(ScalarsExt, ℂ))
    (p : SimilitudeArchimedeanSector I n) (χ : SimilitudeArchScalarTorus (I × Fin l) →ₜ* Circle)
    (hnorm : ∀ q : C(Scalars, ℂ), (∫ x, h x * q x ∂a.base.measureScalar) =
      ∫ x, h' x * q (similitudeArchScalarNorm l x) ∂a.extension.measureScalar)
    (q : C_c(G∞, ℂ)) :
    (∫ x, similitudeChartTensor a.base h p x * q x ∂U.infiniteMeasure) =
      ∫ x, similitudeChartTensor a.extension h' (p.repeatTypes χ) x *
        q (similitudeRealNorm D a x) ∂W.infiniteMeasure := by
  let := a.base.measureCompactHaar
  let := a.base.measureCompactProbability
  let := a.extension.measureCompactHaar
  let := a.extension.measureCompactProbability
  let Q : Scalars × CompactFactors → ℂ := fun z => q (a.base.coordinates.symm z)
  have hQ : Continuous Q := q.continuous.comp a.base.coordinates.symm.continuous
  let norm : ScalarsExt × CompactFactorsExt → Scalars × CompactFactors :=
    fun z => (similitudeArchScalarNorm l z.1, similitudeArchCompactNorm l z.2)
  have hN : Continuous norm :=
    ((similitudeArchScalarNormHom I l).continuous.comp continuous_fst).prodMk
      ((continuous_archCompactNorm (k := k) (n := n) (l := l)).comp continuous_snd)
  let F : C(Scalars, ℂ) := ⟨fun s => ∫ z, p.compactProjector z * Q (s, z) ∂a.base.measureCompact, by
    have hc : Continuous (Function.uncurry fun (s : Scalars) (z : CompactFactors) =>
        p.compactProjector z * Q (s, z)) :=
      (p.continuous_compactProjector.comp continuous_snd).mul hQ
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      («μ» := a.base.measureCompact) hc isCompact_univ⟩
  calc
    _ = ∫ s, h s * F s ∂a.base.measureScalar := by
      simpa only [F, Q, ContinuousMap.coe_mk, ContinuousMulEquiv.symm_apply_apply] using
        integral_similitudeChartTensor_mul a.base ha h p Q hQ
    _ = ∫ s, h' s * F (similitudeArchScalarNorm l s) ∂a.extension.measureScalar := hnorm F
    _ = ∫ s, h' s * (∫ z, (p.repeatTypes χ).compactProjector z * Q (norm (s, z))
        ∂a.extension.measureCompact) ∂a.extension.measureScalar := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun s => congrArg (h' s * ·)
        (integral_repeatTypes_compactProjector a.base.measureCompact D.cyclic.pos
          a.extension.measureCompact p χ (fun z => Q (similitudeArchScalarNorm l s, z))
          (hQ.comp (continuous_const.prodMk continuous_id))).symm
    _ = _ := (integral_similitudeChartTensor_mul a.extension ha' h' (p.repeatTypes χ)
      (Q ∘ norm) (hQ.comp hN)).symm

/-- At fixed finite factors there are matching archimedean tests with the
upper projection and the descended lower projection. A non-descending
character gives zero scalar density on the lower torus. -/
theorem exists_similitudeMatchingArchimedeanTests
    {U : SimilitudeTensorLevel k G S} {W : SimilitudeTensorLevel k H S}
    (a : SimilitudeGlobalArchimedeanCharts D)
    (ha : BaseLevel a.base U) (ha' : ExtensionLevel a.extension W)
    (f : SimilitudeTensorTest k G U) (φ : SimilitudeTensorTest k H W)
    (p : SimilitudeArchimedeanSector I n) (χ : SimilitudeArchScalarTorus (I × Fin l) →ₜ* Circle) :
    ∃ (f' : SimilitudeTensorTest k G U) (φ' : SimilitudeTensorTest k H W) (h : C_c(Scalars, ℂ)),
      f'.atFinite = f.atFinite ∧ φ'.atFinite = φ.atFinite ∧
      SimilitudeArchimedeanMatch D a f' φ' ∧
      IsSimilitudeArchimedeanProjection a.extension (p.repeatTypes χ) φ'.arch ∧
      (∀ ζ : SimilitudeArchScalarTorus I →ₜ* Circle, χ = ζ.comp a.torusNorm →
        IsSimilitudeArchimedeanProjection a.base { p with character := ζ } f'.arch) ∧
      f'.arch = similitudeChartTensor a.base h p ∧
      ((¬ ∃ ζ : SimilitudeArchScalarTorus I →ₜ* Circle, χ = ζ.comp a.torusNorm) →
        ∀ q : C(SimilitudeArchScalarTorus I, ℂ),
          ∫ x, h x * q (a.base.torus x) ∂a.base.measureScalar = 0) := by
  let := a.base.measureScalarHaar
  let := a.extension.measureScalarHaar
  obtain ⟨raw, raw', hχ, hnorm, hζ, hzero⟩ := exists_similitudeScalarConvolutionPair D a χ
  let h := compactlySupportedMulConvolution a.base.measureScalar raw raw
  let h' := compactlySupportedMulConvolution a.extension.measureScalar raw' raw'
  let p' := p.repeatTypes χ
  let f' := f.withArchSelfConvolution (similitudeChartTensor a.base h p)
    (similitudeChartTensor a.base raw p) (similitudeChartTensor_selfConvolution a.base ha raw p)
  let φ' := φ.withArchSelfConvolution (similitudeChartTensor a.extension h' p')
    (similitudeChartTensor a.extension raw' p')
    (similitudeChartTensor_selfConvolution a.extension ha' raw' p')
  refine ⟨f', φ', h, rfl, rfl, ?_, ?_, ?_, rfl, hzero⟩
  · intro q _
    exact integral_chartTensor_norm D a ha ha' h h' p χ hnorm q
  · refine ⟨h', fun x => ?_, hχ⟩
    change similitudeChartTensor a.extension h' p' (a.extension.coordinates.symm x) = _
    rw [similitudeChartTensor_apply, ContinuousMulEquiv.apply_symm_apply]
  · intro ζ hχζ
    refine ⟨h, fun x => ?_, hζ ζ hχζ⟩
    change similitudeChartTensor a.base h p (a.base.coordinates.symm x) = _
    rw [similitudeChartTensor_apply, ContinuousMulEquiv.apply_symm_apply]
    rfl

/-- Matching sector tests at the given levels, with vanishing lower action
for an upper scalar character outside the norm pullbacks. -/
theorem similitudeArchimedeanTestReplacement
    (hG : IsConnectedReductive G)
    {U : SimilitudeTensorLevel k G S} {W : SimilitudeTensorLevel k H S}
    (a : SimilitudeGlobalArchimedeanCharts D)
    (ha : BaseLevel a.base U) (ha' : ExtensionLevel a.extension W)
    (d : SimilitudeTraceNormalization k G iG)
    (f : SimilitudeTensorTest k G U) (φ : SimilitudeTensorTest k H W) :
    SimilitudeArchimedeanTestReplacement D a d f φ := by
  intro p χ
  obtain ⟨f', φ', h, hf, hφ, hmatch, hProj', hProj, hArch, hzero⟩ :=
    exists_similitudeMatchingArchimedeanTests D a ha ha' f φ p χ
  exact ⟨f', φ', hf, hφ, hmatch, hProj', hProj, fun hχ =>
    similitudeIntegratedAction_eq_zero_of_scalar hG d a.base ha f' h p hArch (hzero hχ)⟩

end Langlands.BaseChange.Unitary
