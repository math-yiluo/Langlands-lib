import Langlands.Automorphic.GroupSchemeActualDifferential
import Langlands.Covering.KazhdanPatterson.KPRankTwoCanonicalBounds
import Langlands.Covering.KazhdanPatterson.KPRankTwoHeightSeries
import Langlands.Covering.KazhdanPatterson.KPRankTwoSpectralIntegrability

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CategoryTheory.MonObj CompactlySupported ENNReal InnerProductSpace Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.GroupScheme.RealTorusSpace

local notation "X₁" => (Fin 1 → ℝ)
local notation "ω" => (((Fintype.card Bool : ℝ≥0∞)⁻¹) • spectralMeasure 1)
variable {F : Type} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {p : P ⟶ G} (hG : IsConnectedReductive G) {N d : ℕ}
  (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs)
  (er : (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p)
  {J : Type} (κ : ℝ) (E : J → ComplexCharacterParameter F P → AdelicGroupPoints F G → ℂ)
local notation "H" => AdelicGroupPoints F G
local notation "dC" => canonicalMeasure F G
local notation "Λ" => ComplexCharacterParameter F P
local notation "Disc" => discreteSpectrum F G hG

/-- The continuous projected expansion along the relative parameter line, including mixed tests. -/
def EisensteinLineExpansion : Prop :=
  CanonicalSquareExpansion hG ω κ (fun o : J × X₁ => E o.1 (imaginaryParameter F P (er o.2).val)) ∧
  ∀ (u v : C_c(H, ℂ)) (s : Set (CanonicalQuotient F G)), IsCompact s →
    let q := eisensteinPair er κ E u v
    (∑' j, ∫⁻ z, ‖q j z‖ₑ ∂((dC).restrict s).prod ω) < ⊤ ∧
    (∀ j, Integrable (q j) (((dC).restrict s).prod ω)) ∧
    continuousDiagonal Disc (canonicalRow hG u) (canonicalRow hG v) s = cutoffSeries ((dC).restrict s) ω q

section
variable {M U : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P} {a : A.toGrp ⟶ M}
  (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)

theorem eisensteinLineExpansion (hu : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hN : 0 < N) (hr : IsClosedSubgroup rho) (hk : IsMaximalCompactSubgroup F G K)
    (hκ : 0 < κ) {v : J → H → ℂ}
    (hv : ∀ j, IsSquareIntegrableInducedForm K hK.isCompact rho hs hc p iU l (v j))
    (hE : ∀ j, ∃ D : Set Λ, range (imaginaryParameter F P) ⊆ D ∧
      (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E j lam g) D) ∧
      ∃ c : ℝ, ∀ lam, r.IsRegularParameter hA hT c lam → E j lam = hK.eisensteinSeries (v j) lam)
    (hcut : ∀ (u w : C_c(H, ℂ)) (s : Set (CanonicalQuotient F G)), IsCompact s →
      let q := eisensteinPair er κ E u w
      (∑' j, ∫⁻ z, ‖q j z‖ₑ ∂((dC).restrict s).prod ω) < ⊤ ∧
      (∀ j, Integrable (q j) (((dC).restrict s).prod ω)) ∧
      continuousDiagonal Disc (canonicalRow hG u) (canonicalRow hG w) s = cutoffSeries ((dC).restrict s) ω q) :
    EisensteinLineExpansion hG er κ E := by
  refine ⟨⟨hκ, ?_, ?_, ?_⟩, hcut⟩
  · rintro ⟨j,x⟩
    obtain ⟨D, hD, he, hre⟩ := hE j
    have := finiteDimensional_complexCharacterParameter r hG
    have : FiniteDimensional ℝ (RealCharacterParameter F P) :=
      ImaginaryAxis.finiteDimensional_real («X» := rationalCharacters P)
    let e := (Module.finBasis ℝ (RealCharacterParameter F P)).equivFun.symm
    have h := continuous_eisensteinContinuation_imaginary r hA hT hK eisensteinMeromorphicContinuation
      hG hu rho hN hr hs hc hk (hv j).1 he hre hD e
    simpa only [Function.comp_def, id_eq, LinearEquiv.apply_symm_apply] using
      h.comp ((continuous_const (y := e.symm (er x).val)).prodMk (continuous_id (X := H)))
  · rintro ⟨j,x⟩
    obtain ⟨D, hD, he, hre⟩ := hE j
    apply LeftCosetSpace.invariant_sup (canonicalSubgroup F G) (Δ := AdelicGroupPoints.rationalSubgroup F G)
    · intro z hz g
      rw [← Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F G hz) g]
      exact eisensteinContinuation_relative_splitCentreInvariant r hA hT hG hK (hv j).2.1 he hre
        (er x).property (hD ⟨_, rfl⟩) z hz g
    · exact eisensteinContinuation_leftRationalInvariant hK (hv j).1.1 hu r hA hT hG he hre (hD ⟨_, rfl⟩)
  · intro f
    refine ⟨fun j => ?_, fun s hs' => ⟨⟨(hcut f f s hs').1, (hcut f f s hs').2.1⟩, (hcut f f s hs').2.2⟩⟩
    obtain ⟨D, hD, he, hre⟩ := hE j
    exact continuous_quotientCoefficient r hA hT hG hK rho hs hc er hu hN hr hk (hv j) hD he hre f
end

variable [MeasurableSpace J] [MeasurableSingletonClass J] [Countable J]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))
  (α : characterLattice T) (Y : V T)
  (hα : simpleRelativeRoots i ν = {α}) (hY : 0 < RealTorusSpace.eval T α Y)
local notation "U" => truncatedProduct hG hi D hK hρ Y
local notation "C" => canonicalHeightCutoff hG hi hK hρ α Y
local notation "dQ" => normOneRationalQuotientHaarMeasure F G
variable {hG er κ E rho}

include hν hα hY in
/-- Along a positive ray the absolutely integrable truncated series differs from
its characteristic cutoff diagonal by a term tending to zero. -/
theorem EisensteinLineExpansion.truncation (h : EisensteinLineExpansion hG er κ E)
    (hN : 0 < N) (hr : IsClosedSubgroup rho) {u v : C_c(H, ℂ)}
    (hu : IsAdelicTestFunction F G u) (hv : IsAdelicTestFunction F G v) :
    (∀ᶠ R : ℝ in atTop, SeriesIntegrable ((dQ).prod ω)
      (U (lineConvolution er E u) (lineConvolution er E v) R)) ∧
    Tendsto (fun R => cutoffSeries dQ ω
      (U (lineConvolution er E u) (lineConvolution er E v) R) / (κ : ℂ) ^ 2 -
      continuousDiagonal Disc (canonicalRow hG u) (canonicalRow hG v) (C R))
        atTop (𝓝 0) := by
  obtain ⟨e, ⟨atlas⟩⟩ := exists_normOneLieAtlas F G hG
  have hcomm := adelicDifferentialCommutator_of_smooth F G hG.smoothDimension_spec
  have hg := h.1.convolutionGrowth hN hr univ
  have hf (w : C_c(H, ℂ)) (hw : IsAdelicTestFunction F G w) :
      SpectralGrowth atlas rho (Measure.count.prod ω) (Function.uncurry (lineConvolution er E w)) :=
    ConvolutionGrowth.spectralGrowth atlas hcomm hg hw (subset_univ _)
  let : (spectralMeasure 1).IsAddHaarMeasure := by
    unfold spectralMeasure
    refine Measure.IsAddHaarMeasure.smul _ (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)) ?_
    exact ENNReal.pow_ne_top (by simp [Real.pi_pos])
  let : (ω).IsAddHaarMeasure := Measure.IsAddHaarMeasure.smul _ (by simp) (by simp)
  have ht := SpectralGrowth.truncated_series atlas hG hi hν D hK hρ rho ω α Y hα hY hN hr
    (lineConvolution er E u) (lineConvolution er E v) (hf u hu) (hf v hv)
  refine ⟨by simpa only [div_one] using ht 1, ?_⟩
  exact tendsto_truncatedSeries_sub_diagonal hG hi hν D hK hρ α Y hα hY κ er E u v
    (fun j x => h.1.2.2.1 (j,x)) (h.2 u v) (ht _).frequently

end Langlands.KazhdanPatterson.RankTwoMoments
