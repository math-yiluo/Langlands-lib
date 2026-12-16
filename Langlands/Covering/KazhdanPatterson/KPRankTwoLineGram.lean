import Langlands.Covering.KazhdanPatterson.KPRankTwoLineIntegral
import Langlands.Covering.KazhdanPatterson.KPRankTwoLineData
import Langlands.Global.AdelicRelativeTruncationGammaTermPolyExpReduction

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported ENNReal NNReal InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Aubert.General.RepresentedParabolic
open Filter Langlands.GroupScheme.RealTorusSpace
open scoped _root_.Topology
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  (J : ArthurTruncation.StandardIndex hG hi ν)
variable {K : Subgroup (AdelicGroupPoints F G)} (hK : ∀ S : ArthurTruncation.StandardIndex hG hi ν, IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
local notation "H" => AdelicGroupPoints F G
local notation "Λ" => ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots)
local notation "AI" => ArthurTruncation.StandardIndex hG hi ν
local notation "P[" S "]" => Standard.parabolicScheme i ν (ArthurTruncation.StandardIndex.roots S)
open scoped Classical TensorProduct
local notation "X₁" => (Fin 1 → ℝ)
variable (er : (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (Standard.parabolicHom i ν J.roots))
variable (hρ : Function.Bijective (restrictToTorus F i ν ∅))
  (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (L : ∀ S : ArthurTruncation.StandardIndex hG hi ν, LeviChart hG hi S hK)
  (Z : CentreChart (F := F) (i := i)) (Y : V T)
local notation "dQ" => normOneRationalQuotientHaarMeasure F G

/-- Haar measure of the central chart relative to the fixed norm-one Haar measure. -/
def CentreChart.haarFactor : ℝ≥0 :=
  let := Z.haar
  Measure.haarScalarFactor Z.measure (Measure.haar : Measure (normOneSubgroup F G))

omit [Mono i.hom.hom.left] in
theorem CentreChart.haarFactor_pos : 0 < Z.haarFactor := by
  let := Z.haar
  exact Measure.haarScalarFactor_pos_of_isHaarMeasure Z.measure Measure.haar

omit [Mono i.hom.hom.left] in
theorem CentreChart.quotient_measure :
    LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F G)
      (isDiscrete_rationalNormOneSubgroup F G) Z.measure = Z.haarFactor • dQ := by
  let := Z.haar
  have he : Z.measure = Z.haarFactor • (Measure.haar : Measure (normOneSubgroup F G)) :=
    Measure.isMulLeftInvariant_eq_smul Z.measure Measure.haar
  rw [he]
  exact LeftCosetSpace.discreteQuotientMeasure_smul _ _ _

variable {Ix : Type}
  (E B B' : Ix → ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) → AdelicGroupPoints F G → ℂ)
  (u v : C_c(AdelicGroupPoints F G, ℂ))

/-- The diagonal Gram entries on the relative imaginary line, indexed by the inducing basis. -/
def lineGram (R : ℝ) (j : Ix) (t : ℝ) : ℂ :=
  truncatedGram hG hi D J hρ hK₀ (fun S => (L S).n) (fun S => (L S).e) Z.measure
    (corootPath (L J).e er) Y (B j) (B' j) R t t

local notation "U" => truncatedProduct hG hi D hK₀ hρ Y
local notation "A" => lineGram hG hi D J hK er hρ hK₀ L Z Y B B'
local notation "cZ" => (Z.haarFactor : ℂ)
variable (huB : ∀ j (t : RealCharacterParameter F (Standard.parabolicScheme i ν J.roots)) g,
    rightConvolution F G u (E j (imaginaryParameter F _ t)) g = B j (imaginaryParameter F _ t) g)
  (hvB : ∀ j (t : RealCharacterParameter F (Standard.parabolicScheme i ν J.roots)) g,
    rightConvolution F G v (E j (imaginaryParameter F _ t)) g = B' j (imaginaryParameter F _ t) g)

include huB hvB in
theorem lineGram_lineIntegral (R : ℝ) :
    LineIntegral dQ (U (lineConvolution er E u) (lineConvolution er E v) R) (A R) cZ := by
  intro j t
  unfold lineGram truncatedGram
  dsimp only
  rw [Z.quotient_measure, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  simp only [truncatedPath, corootPath_apply, truncatedProduct, lineConvolution,
    convolvedEisenstein, huB, hvB]

variable [MeasurableSpace Ix] [MeasurableSingletonClass Ix] [Countable Ix]
  {rho} {κ : ℝ}

include hν huB hvB in
/-- The real Gram series, normalized by the central Haar factor, the Weyl-weighted
line measure and the square of the Eisenstein scaling, recovers the continuous
cutoff diagonal up to an error tending to zero. -/
theorem lineGram_truncation (α : characterLattice T) (hα : simpleRelativeRoots i ν = {α})
    (hY : 0 < RealTorusSpace.eval T α Y) (h : EisensteinLineExpansion hG er κ E)
    (hN : 0 < N) (hr : IsClosedSubgroup rho)
    (hu : IsAdelicTestFunction F G u) (hv : IsAdelicTestFunction F G v) :
    (∀ᶠ R : ℝ in atTop, SeriesIntegrable volume (A R)) ∧
    Tendsto (fun R => (∑' j, ∫ t, A R j t) / (cZ * (4 * Real.pi : ℂ) * (κ : ℂ) ^ 2) -
      continuousDiagonal (discreteSpectrum F G hG) (canonicalRow hG u) (canonicalRow hG v)
        (canonicalHeightCutoff hG hi hK₀ hρ α Y R)) atTop (𝓝 0) := by
  have hg := lineGram_lineIntegral hG hi D J hK er hρ hK₀ L Z Y E B B' u v huB hvB
  obtain ⟨hf, ht⟩ := h.truncation hi hν D hK₀ hρ α Y hα hY hN hr hu hv
  refine ⟨hf.mono fun R hR => (hg R).integrable hR, ht.congr' (Eventually.of_forall fun R => ?_)⟩
  have hz : cZ * (4 * Real.pi : ℂ) ≠ 0 := by
    have hp := Z.haarFactor_pos
    exact_mod_cast (by positivity : (Z.haarFactor : ℝ) * (4 * Real.pi) ≠ 0)
  dsimp only
  rw [(hg R).series, mul_div_mul_left _ _ hz]

end Langlands.KazhdanPatterson.RankTwoMoments
