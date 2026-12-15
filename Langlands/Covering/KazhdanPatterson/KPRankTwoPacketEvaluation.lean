import Langlands.Covering.KazhdanPatterson.KPRankTwoCanonicalRows
import Langlands.Global.AdelicRelativeSpectralTransformRange
import Langlands.Global.AdelicWavePacketConvolutionReduction
import Langlands.Global.AdelicRelativeWavePacketDescentProof
import Langlands.Global.AdelicEisensteinContinuationProof
import Langlands.Global.ImaginaryAxisCoordinates

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration

variable {F : Type} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffine U.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P} {a : A.toGrp ⟶ M}
  (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  (hG : IsConnectedReductive G) {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs) {n k : ℕ}
  (e : (Fin n → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p)

local notation "H" => AdelicGroupPoints F G
local notation "dY" => canonicalMeasure F G
local notation "X" => (Fin n → ℝ)
local notation "Λ" => ComplexCharacterParameter F P

/-- Evaluation of a relative packet with the test function convolved into
each continued Eisenstein series. -/
def packetEvaluation (f : C_c(H, ℂ)) (c : Fin k → X → ℂ) (E : Fin k → Λ → H → ℂ) (g : H) : ℂ :=
  ∫ x, ∑ j, c j x * rightConvolution F G f
    (E j (imaginaryParameter F P (e x : RealCharacterParameter F P))) g ∂(spectralMeasure n)

omit [IsAffine U.X.left] in
include hG in
private theorem continuous_relative (hu : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hN : 0 < N) (hr : IsClosedSubgroup rho) (hk : IsMaximalCompactSubgroup F G K)
    {v : H → ℂ} (hv : IsSquareIntegrableInducedForm K hK.isCompact rho hs hc p iU l v)
    {E : Λ → H → ℂ} {D : Set Λ} (hD : Set.range (imaginaryParameter F P) ⊆ D)
    (hE : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D)
    (hre : ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hK.eisensteinSeries v lam) :
    Continuous fun q : X × H => E (imaginaryParameter F P (e q.1 : RealCharacterParameter F P)) q.2 := by
  have := finiteDimensional_complexCharacterParameter r hG
  have : FiniteDimensional ℝ (RealCharacterParameter F P) :=
    ImaginaryAxis.finiteDimensional_real («X» := rationalCharacters P)
  let full := (Module.finBasis ℝ (RealCharacterParameter F P)).equivFun.symm
  let u := full.symm.toLinearMap.comp ((relativeParameterSpace (F := F) p).subtype.comp e.toLinearMap)
  have he := continuous_eisensteinContinuation_imaginary r hA hT hK eisensteinMeromorphicContinuation
    hG hu rho hN hr hs hc hk hv.1 hE hre hD full
  have hu' := he.comp (((u.continuous_of_finiteDimensional).comp (continuous_fst (Y := H))).prodMk continuous_snd)
  simpa only [Function.comp_def, u, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    Submodule.subtype_apply] using hu'

/-- Pairing with the canonical row evaluates the packet after convolving its
Eisenstein series. The formula holds at each representative of a quotient point. -/
theorem canonicalRow_inner_packet (hu : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hN : 0 < N) (hr : IsClosedSubgroup rho) (hk : IsMaximalCompactSubgroup F G K)
    {v : Fin k → H → ℂ} {c : Fin k → X → ℂ} {E : Fin k → Λ → H → ℂ} {D : Set Λ}
    (hv : ∀ j, IsSquareIntegrableInducedForm K hK.isCompact rho hs hc p iU l (v j))
    (hcoeff : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (c j) ∧ HasCompactSupport (c j))
    (hD : Set.range (imaginaryParameter F P) ⊆ D)
    (hE : ∀ j g, IsMeromorphicInCoordinatesOn (fun lam => E j lam g) D)
    (hre : ∀ j, ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E j lam = hK.eisensteinSeries (v j) lam)
    {w : Lp ℂ 2 dY} (hw : w =ᵐ[dY] fun y => ∫ x, ∑ j, c j x *
      E j (imaginaryParameter F P (e x : RealCharacterParameter F P)) y.out ∂(spectralMeasure n))
    (f : C_c(H, ℂ)) (g : H) :
    inner ℂ (canonicalRow hG f (LeftCosetSpace.mk
      (canonicalRationalSubgroup F G) g)) w = packetEvaluation e f c E g := by
  let Φ (j : Fin k) (x : X) := E j (imaginaryParameter F P (e x : RealCharacterParameter F P))
  let Θ (y : H) := ∫ x, ∑ j, c j x * Φ j x y ∂(spectralMeasure n)
  have hi := (relativeWavePacketDescent F G P M U A p iU l a r hA hT hG hu K hK rho hs hc Θ
    ⟨n, e, k, v, c, E, D, hv, hcoeff, hD, hE, hre, rfl⟩).1
  have := isFiniteMeasureOnCompacts_spectralMeasure n
  rw [canonicalRow_mk, canonicalL2Smoothing_eq_rightConvolution hG hi hw]
  exact rightConvolution_packet_eq (ν := spectralMeasure n) f.continuous f.hasCompactSupport
    (fun j => (hcoeff j).1.continuous) (fun j => (hcoeff j).2) (Φ := Φ)
    (fun j => continuous_relative r hA hT hG hK rho hs hc e hu hN hr hk (hv j) hD (hE j) (hre j)) g

/-- The responses to smooth compactly supported relative packets determine the
projected row whenever these packets span the continuous spectrum. -/
theorem continuousRow_eq_iff (hu : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hN : 0 < N) (hr : IsClosedSubgroup rho) (hk : IsMaximalCompactSubgroup F G K)
    (hspan : (discreteSpectrum F G hG)ᗮ = parabolicSpectrum hK rho hs hc iU l r hA hT)
    (f : C_c(H, ℂ)) (g : H) (z : Lp ℂ 2 dY) (hz : z ∈ (discreteSpectrum F G hG)ᗮ) :
    (discreteSpectrum F G hG)ᗮ.starProjection
      (canonicalRow hG f (LeftCosetSpace.mk (canonicalRationalSubgroup F G) g)) = z ↔
    ∀ (m t : ℕ) (u : (Fin m → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p)
      (v : Fin t → H → ℂ) (c : Fin t → (Fin m → ℝ) → ℂ) (E : Fin t → Λ → H → ℂ) (D : Set Λ),
      (∀ j, IsSquareIntegrableInducedForm K hK.isCompact rho hs hc p iU l (v j)) →
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (c j) ∧ HasCompactSupport (c j)) →
      Set.range (imaginaryParameter F P) ⊆ D →
      (∀ j g', IsMeromorphicInCoordinatesOn (fun lam => E j lam g') D) →
      (∀ j, ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E j lam = hK.eisensteinSeries (v j) lam) →
      ∀ w : Lp ℂ 2 dY, (w =ᵐ[dY] fun y => ∫ x, ∑ j, c j x *
        E j (imaginaryParameter F P (u x : RealCharacterParameter F P)) y.out ∂(spectralMeasure m)) →
      inner ℂ z w = packetEvaluation u f c E g := by
  let row := canonicalRow hG f (LeftCosetSpace.mk (canonicalRationalSubgroup F G) g)
  constructor
  · intro he m t u v c E D hv hcoeff hD hE hre w hw
    have hw' : w ∈ (discreteSpectrum F G hG)ᗮ := by
      rw [hspan]
      apply Submodule.le_topologicalClosure
      exact Submodule.subset_span ⟨_, ⟨m, u, t, v, c, E, D, hv, hcoeff, hD, hE, hre, rfl⟩, hw⟩
    have hp := Submodule.starProjection_inner_eq_zero row w hw'
    rw [inner_sub_left, he] at hp
    exact (sub_eq_zero.mp hp).symm.trans
      (canonicalRow_inner_packet r hA hT hG hK rho hs hc u hu hN hr hk hv hcoeff hD hE hre hw f g)
  · intro h
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hz
    have hl : (discreteSpectrum F G hG)ᗮ ≤ (innerSL ℂ (row - z)).ker := by
      rw [hspan]
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) (ContinuousLinearMap.isClosed_ker _)
      rintro w ⟨Θ, ⟨m, u, t, v, c, E, D, hv, hcoeff, hD, hE, hre, rfl⟩, hw⟩
      change inner ℂ (row - z) w = 0
      rw [inner_sub_left, sub_eq_zero, h m t u v c E D hv hcoeff hD hE hre w hw]
      exact canonicalRow_inner_packet r hA hT hG hK rho hs hc u hu hN hr hk hv hcoeff hD hE hre hw f g
    exact fun _ hw => hl hw

end Langlands.KazhdanPatterson.RankTwoMoments
