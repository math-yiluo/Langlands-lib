import Langlands.BaseChange.Unitary.SimilitudeFiniteSpectralProjector
import Langlands.Global.AdelicGroupProductNaturality
import Langlands.TraceFormula.IsotypicTrace.TwistCovariance
import Langlands.TraceFormula.RestrictedTensor.LocalTrace

/-! # Finite spectra and twisted trace vanishing for the real sectors -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField _root_.Algebra
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme Langlands.Hecke Langlands.TraceFormula
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.BaseChange.Unitary

section Covariance

variable {k : Type} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G} {τ : Aut G}

local notation "A" => AdelicGroupPoints k G
local notation "Af" => FiniteAdelicGroupPoints k G
local notation "T" => Gm (Spec (CommRingCat.of k))
local notation "e" => splitTorus.gmIso (Spec (CommRingCat.of k))
local notation "μQ" => positiveRationalQuotientHaarMeasure k G T i

private theorem similitudeIntegratedAction_mul_twist
    (d : SimilitudeTraceNormalization k G i) (σ : SimilitudeTwistNormalization k G i τ)
    (f : C_c(A, ℂ)) :
    similitudeIntegratedAction k G i d f * similitudeTwistAction k G i σ =
      similitudeTwistAction k G i σ *
        similitudeIntegratedAction k G i d (f.comp (adelicAut k τ).toHomeomorph.toCocompactMap) := by
  let := d.finiteIndex
  let := d.rightInvariant
  let Θ := adelicAut k τ
  let J := similitudeTwistAction k G i σ
  let π := haarQuotientL2BoundedRightAction k G T i d.injective PUnit e d.central
  let g := f.comp Θ.toHomeomorph.toCocompactMap
  obtain ⟨m, hm, hperiod⟩ := adelicAut_isOfFinOrder_iterate k τ σ.finiteOrder
  let dg : Measure A := Measure.haar
  have hΘ : MeasurePreserving Θ dg dg := measurePreserving_of_iterate Θ hm hperiod dg
  have hJ : ∀ a x, J (π a x) = π (Θ a) (J x) :=
    IsotypicTrace.twistOperator_quotientL2RightTranslate k G T i μQ
      (haarQuotientMeasureRightInvariant k G T i d.injective PUnit e d.central)
      Θ σ.preservesSubgroup σ.preservesMeasure
  refine ContinuousLinearMap.ext fun v => ?_
  have hI : Integrable (fun x => g x • π x v) dg :=
    haarQuotientL2ActionIntegrand_integrable k G T i d.injective PUnit e d.central dg g
      (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport) v
  change (∫ x, f x • π x (J v) ∂dg) = J (∫ x, g x • π x v ∂dg)
  rw [← J.integral_comp_comm hI,
    ← hΘ.integral_comp Θ.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun x => f x • π x (J v))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change f (Θ x) • π (Θ x) (J v) = J (f (Θ x) • π x v)
    rw [map_smul, hJ]

omit [LocallyOfFiniteType G.X.hom] in
private theorem pair_finite_adelicMap (j : G ⟶ G) (x : Af) :
    pair k G 1 (finite k G (AdelicGroupPoints.map k G G j (pair k G 1 x))) =
      AdelicGroupPoints.map k G G j (pair k G 1 x) := by
  rw [map_pair, map_one, finite_pair]

private def finiteFactorAut (τ : Aut G) : Af ≃ₜ Af where
  toFun x := finite k G (adelicAut k τ (ofFinite k G x))
  invFun x := finite k G ((adelicAut k τ).symm (ofFinite k G x))
  left_inv x := by
    simp only [ofFinite_eq_pair]
    rw [show pair k G 1 (finite k G (adelicAut k τ (pair k G 1 x))) =
      adelicAut k τ (pair k G 1 x) from pair_finite_adelicMap τ.asIso.hom x]
    rw [ContinuousMulEquiv.symm_apply_apply, finite_pair]
  right_inv x := by
    simp only [ofFinite_eq_pair]
    rw [show pair k G 1 (finite k G ((adelicAut k τ).symm (pair k G 1 x))) =
      (adelicAut k τ).symm (pair k G 1 x) from pair_finite_adelicMap τ.asIso.inv x]
    rw [ContinuousMulEquiv.apply_symm_apply, finite_pair]
  continuous_toFun := (finite k G).continuous.comp
    ((adelicAut k τ).continuous.comp (ofFinite k G).continuous)
  continuous_invFun := (finite k G).continuous.comp
    ((adelicAut k τ).symm.continuous.comp (ofFinite k G).continuous)

omit [LocallyOfFiniteType G.X.hom] in
private theorem finite_adelicAut (x : A) :
    finite k G (adelicAut k τ x) = finiteFactorAut τ (finite k G x) := by
  change finite k G (adelicAut k τ x) =
    finite k G (adelicAut k τ (ofFinite k G (finite k G x)))
  simp only [adelicAut_apply, finite_map, finite_ofFinite]

end Covariance

section Sectors

variable {I : Type} [Fintype I] {n : ℕ}

private def permuteCompactSector (p : SimilitudeArchimedeanSector I n) (r : Equiv.Perm I) :
    SimilitudeArchimedeanSector I n where
  dimension j := p.dimension (r.symm j)
  dimension_pos j := p.dimension_pos (r.symm j)
  compactType j := p.compactType (r.symm j)
  continuousType j := p.continuousType (r.symm j)
  irreducible j := p.irreducible (r.symm j)
  character := p.character

private theorem permuteCompactSector_projector (p : SimilitudeArchimedeanSector I n)
    (r : Equiv.Perm I) (x : SimilitudeArchCompact I n) :
    (permuteCompactSector p r).compactProjector x = p.compactProjector (fun j => x (r j)) := by
  unfold SimilitudeArchimedeanSector.compactProjector
  apply Fintype.prod_equiv r.symm
  intro j
  simp only [permuteCompactSector, Equiv.apply_symm_apply]
  rfl

end Sectors

section Trace

variable {k : Type} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G} {τ : Aut G} {I : Type} [Fintype I] {n : ℕ}

local notation "Scalars" => SimilitudeArchScalars I
local notation "A" => AdelicGroupPoints k G
local notation "Af" => FiniteAdelicGroupPoints k G
local notation "A∞" => InfiniteAdelicGroupPoints k G

private local instance : MeasurableSpace A∞ := borel _
private local instance : MeasurableSpace Af := borel _
private local instance : BorelSpace A∞ := ⟨rfl⟩
private local instance : BorelSpace Af := ⟨rfl⟩

variable {S : Finset (Langlands.Global.FinitePlace k)}
  {U : SimilitudeTensorLevel k G S}

/-- A sector whose compact projector moves under the real cyclic action
has zero twisted trace. -/
theorem operatorTrace_similitudeTwist_eq_zero_of_movedSector
    (hG : IsConnectedReductive G)
    (a : SimilitudeArchimedeanChart (k := k) (G := G) i I n) (ha : a.AtLevel U)
    (d : SimilitudeTraceNormalization k G i) (σ : SimilitudeTwistNormalization k G i τ)
    (φ : SimilitudeTensorTest k G U) (p : SimilitudeArchimedeanSector I n)
    (hp : IsSimilitudeArchimedeanProjection a p φ.arch)
    (r : Equiv.Perm I) (hAction : ∀ x : A∞,
      a.coordinates (G.affinePointsTarget τ.asIso.hom (CommAlgCat.of k (InfiniteAdeleRing k)) x) =
        (fun j => (a.coordinates x).1 (r j), fun j => (a.coordinates x).2 (r j)))
    (hmoved : ∃ x : SimilitudeArchCompact I n,
      p.compactProjector (fun j => x (r j)) ≠ p.compactProjector x) :
    operatorTrace ((similitudeIntegratedAction k G i d φ.global).comp
      (similitudeTwistAction k G i σ)) = 0 := by
  obtain ⟨h, hf, hh⟩ := hp
  have hArch : φ.arch = similitudeChartTensor a h p := by
    ext x
    simpa only [ContinuousMulEquiv.symm_apply_apply, similitudeChartTensor_apply]
      using hf (a.coordinates x)
  obtain ⟨b, hb, _⟩ := φ.exists_finiteFactor
  let p' := permuteCompactSector p r
  let h' := h.comp (Homeomorph.piCongrLeft (Y := fun _ : I => NNRealˣ) r).symm.toCocompactMap
  let b' := (TestFunction.toCompactlySupported b).comp (finiteFactorAut τ).toCocompactMap
  let φ' := φ.global.comp (adelicAut k τ).toHomeomorph.toCocompactMap
  have hφ' : φ' = similitudeAdelicTensor (similitudeChartTensor a h' p') b' := by
    ext x
    change φ.global (adelicAut k τ x) = _
    rw [hb, hArch, similitudeAdelicTensor_apply, similitudeChartTensor_apply,
      similitudeChartTensor_apply, finite_adelicAut, adelicAut_apply, infinite_map', hAction,
      permuteCompactSector_projector]
    rfl
  have hne : p'.compactProjector ≠ p.compactProjector := by
    obtain ⟨x, hx⟩ := hmoved
    intro heq
    apply hx
    exact (permuteCompactSector_projector p r x).symm.trans (congrFun heq x)
  let g := similitudeLevelProjector U a p h
  let P := similitudeIntegratedAction k G i d g
  let R := similitudeIntegratedAction k G i d φ.global
  let Tσ := similitudeTwistAction k G i σ
  have hPR : P * R = R := similitudeLevelProjector_mul_tensor hG d a ha p h hh φ hArch
  have hZero : (R * Tσ) * P = 0 := by
    rw [show R * Tσ = Tσ * similitudeIntegratedAction k G i d φ' from
      similitudeIntegratedAction_mul_twist d σ φ.global, mul_assoc]
    rw [show similitudeIntegratedAction k G i d φ' * P =
      similitudeIntegratedAction k G i d (compactlySupportedMulConvolution Measure.haar φ' g) from
        (similitudeIntegratedAction_convolution d φ' g).symm]
    have hconv : compactlySupportedMulConvolution Measure.haar φ' g = 0 := by
      rw [hφ', show g = similitudeLevelProjector U a p h from rfl, similitudeLevelProjector,
        convolution_similitudeAdelicTensor U,
        similitudeChartTensor_convolution_eq_zero a ha h' h p' p hne]
      ext x
      simp [similitudeAdelicTensor_apply]
    rw [hconv]
    have h0 : similitudeIntegratedAction k G i d 0 = 0 := by
      ext x
      rw [haarQuotientL2IntegratedAction_apply]
      simp
    rw [h0, mul_zero]
  have hClass := isTraceClass_similitudeIntegratedAction_of_finiteConvolutionSum k G i d
    φ.global (φ.finiteConvolutionSum)
  have hCyclic := (RestrictedTensor.operatorTrace_comp_comm P (R * Tσ)
    (isTraceClass_precomp R Tσ hClass)).2.2
  change operatorTrace (P * (R * Tσ)) = operatorTrace ((R * Tσ) * P) at hCyclic
  rw [← mul_assoc, hPR, hZero, operatorTrace_zero] at hCyclic
  exact hCyclic

end Trace

section Global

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
local notation "τ" => unitGaloisAut k L G D.generator
local notation "I" => NumberField.InfinitePlace k

variable {S : Finset (Langlands.Global.FinitePlace k)}

local notation "BaseLevel" => SimilitudeArchimedeanChart.AtLevel
  (k := k) («G» := G) (i := iG) («I» := I) (n := n) («S» := S)
local notation "ExtensionLevel" => SimilitudeArchimedeanChart.AtLevel
  (k := k) («G» := H) (i := iH) («I» := I × Fin l) (n := n) («S» := S)

/-- The projected tensor actions have finite rank at both levels, and the
twisted trace vanishes for moved compact sectors. -/
theorem similitudeArchimedeanFiniteSpectra
    (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    {U : SimilitudeTensorLevel k G S} {W : SimilitudeTensorLevel k H S}
    (a : SimilitudeGlobalArchimedeanCharts D)
    (ha : BaseLevel a.base U) (ha' : ExtensionLevel a.extension W)
    (d : SimilitudeTraceNormalization k G iG) (d' : SimilitudeTraceNormalization k H iH)
    (σ : SimilitudeTwistNormalization k H iH τ)
    (f : SimilitudeTensorTest k G U) (φ : SimilitudeTensorTest k H W) :
    SimilitudeArchimedeanFiniteSpectra D a d d' σ f φ := by
  refine ⟨fun p hp => finiteDimensional_similitudeIntegratedAction_of_projection hG d a.base ha p f hp,
    fun p hp => ?_⟩
  let R := similitudeIntegratedAction k H iH d' φ.global
  let Rσ := R.comp (similitudeTwistAction k H iH σ)
  let : FiniteDimensional ℂ R.toLinearMap.range :=
    finiteDimensional_similitudeIntegratedAction_of_projection hH d' a.extension ha' p φ hp
  have hRange : Rσ.toLinearMap.range ≤ R.toLinearMap.range := by
    rintro y ⟨x, rfl⟩
    exact ⟨similitudeTwistAction k H iH σ x, rfl⟩
  exact ⟨inferInstance, Submodule.finiteDimensional_of_le hRange,
    operatorTrace_similitudeTwist_eq_zero_of_movedSector hH a.extension ha' d' σ φ p hp
      (Equiv.prodCongr (Equiv.refl I) (finRotate l)) a.cyclicAction⟩

end Global

end Langlands.BaseChange.Unitary
