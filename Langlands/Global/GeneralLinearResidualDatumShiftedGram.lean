import Langlands.Global.GeneralLinearResidualDatumGramMajorant
import Langlands.Global.GeneralLinearResidualDatumMellinExponent
import Langlands.Automorphic.GeneralLinearCuspidalDatumPacketGram
import Langlands.Automorphic.GeneralLinearCuspidalDatumSectionCuspidalProof

/-! # Gram formula for projected translates on a dominant contour -/
noncomputable section
open MeasureTheory
open scoped NNReal
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct ComplexConjugate InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open GeneralLinearGroupPoints
open Langlands.Analysis
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry

variable (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]

attribute [local instance] Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearIsAffine Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearLocallyOfFiniteType
open Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable (a : ℕ)
local notation "G" => groupScheme (Fin (a + 1)) (CommRingCat.of F)
local notation "hGL" => isConnectedReductive_generalLinear F (Fin (a + 1))
local notation "N" => (a + 1)
variable {b : ℕ} (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)
  {h h' : (Fin b → ℝ) → ℂ}
open GeneralLinearStandardFamily StandardParabolicFamily PrimitiveAdelicHeight
local notation "fam" => family F N
local notation "J" => blockIndex F N (cuspidalDatumShape d hd)
local notation "P" => StandardParabolicFamily.P (family F N) J
local notation "pJ" => StandardParabolicFamily.p (family F N) J
local notation "hK" => isIwasawaCompact_p F N J

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
open Langlands.Automorphic.GroupSchemeFunctions PositiveRealTorus
open CuspidalPairPoles (IsTrivialOnSplitCentre)
local notation "K" => standardCompactPoints F N
local notation "dK" => compactHaarProbability F G K (IsIwasawaCompact.isCompact hK)
local notation "dG" => normOneRationalQuotientHaarMeasure F G
local notation "Y" => (Fin b → ℝ)
local notation "X[" m "]" => (Fin m → ℝ)
local notation "V[" m "]" => EuclideanSpace ℝ (Fin m)

private local instance : Fintype (relativeWeylGroup (fam).i) :=
  have := ArthurRelative.finite_relativeWeylGroup (fam).connectedReductive (fam).maximalSplit
  Fintype.ofFinite _
private local instance : Mono (CommGroupScheme.groupHom ((fam).f J)).hom.hom.left :=
  ((fam).rootPresentation J).mono_groupHom_f

/-- One complete choice of contour coordinates and matching Weyl representatives
for the pairing of a cuspidal datum with itself. -/
structure DatumGramContour where
  m : ℕ
  roots : Fin m ≃ (fam).relativeSimpleRoots J
  e : X[m] →ₗ[ℝ] RealCharacterParameter F P
  relative : ∀ u, e u ∈ relativeParameterSpace (F := F) pJ
  onto : ∀ u ∈ relativeParameterSpace (F := F) pJ, ∃ t, e t = u
  inj : Function.Injective e
  Φ : V[m] →ₗ[ℝ] Y
  Ψ : V[m] →ₗ[ℝ] Y
  hi : Function.Injective Φ
  hj : Function.Injective Ψ
  he : ∀ g, cuspidalDatumCentreProjection d (cuspidalDatumHeight d hd (adelicHomeomorph F N g)) =
    Φ ((hK).mellinHeightCoordinates e g)
  H : Y →ₗ[ℝ] V[m]
  L : Y →ₗ[ℝ] V[m]
  liftH : Φ.comp H = datumCentreMap d
  liftL : Ψ.comp L = datumCentreMap d
  l : ℕ
  w : Fin l → normalizerPoints (fam).i
  c : Fin l → ((fam).M J ⟶ (fam).M J)
  ret : Fin l → (P ⟶ (fam).M J)
  matching : ∃ f : Fin l ≃ (fam).LeviMatchingWeylIndex J J,
    ∀ i, (f i).val = (QuotientGroup.mk (w i) : relativeWeylGroup (fam).i)
  conjugation : ∀ i, IsWeylConjugation pJ ((fam).l J) pJ ((fam).l J) (w i).val (c i)
  retract : ∀ i, (fam).l J ≫ ret i = 𝟙 ((fam).M J)
  scale : ℝ≥0
  pos : 0 < scale
  R : ℝ

namespace DatumGramContour
variable {F a d hd} (C : DatumGramContour F a d hd)

/-- The target height coordinates are dual to the parameter chart given by
pairing with the enumerated relative simple coroots. -/
def HasCorootChart : Prop :=
  ∃ e' : X[C.m] →ₗ[ℝ] RealCharacterParameter F P,
    (∀ u ∈ relativeParameterSpace (F := F) pJ, ∃ t, e' t = u) ∧
    (fam).IsCorootCoordinateMap J C.roots e' ∧
    ∀ g, cuspidalDatumCentreProjection d (cuspidalDatumHeight d hd (adelicHomeomorph F N g)) =
      C.Ψ ((hK).mellinHeightCoordinates e' g)

def Regular (σ : X[C.m]) : Prop :=
  ((fam).rootPresentation J).IsRegularParameter
    ((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1
    (fam).maximalSplit.isSplitSubtorus.1 C.R (realToComplexParameter P (C.e σ))

omit [CompactSpace (AdeleQuotient F)] in
theorem exists_regular : ∃ σ, C.Regular σ := by
  obtain ⟨u, hu, hr⟩ := relativeRegularParameters_nonempty ((fam).rootPresentation J)
    ((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1
    (fam).maximalSplit.isSplitSubtorus.1 C.R
  obtain ⟨σ, rfl⟩ := C.onto u hu
  exact ⟨σ, hr⟩

/-- Spectral point of the initial contour. -/
def point (σ t : X[C.m]) :=
  realToComplexParameter P (C.e σ) + imaginaryParameter F P (((2 * Real.pi) • C.e) t)

/-- The parameter of the second Laplace coefficient in coroot coordinates. -/
def target (σ t : X[C.m]) (i : Fin C.l) (j : Fin C.m) : ℂ :=
  -conj (complexParameterPairing F P (weylParameter ((fam).l J) (C.c i) (C.ret i) (C.point σ t))
    ((fam).relativeCoroot J (C.roots j)))

/-- Untranslated scalar kernel on the initial contour. -/
def kernel (φ : AdelicGL F N → ℂ) (f : Y → ℂ) (σ : X[C.m]) (k : K) (i : Fin C.l) (t : X[C.m]) : ℂ :=
  let ψ := φ ∘ adelicHomeomorph F N
  let op := (hK).intertwiningOperator hK ((fam).iU J) ((fam).l J) ((fam).iU J)
    (C.c i) (C.ret i) (C.w i).val ψ (C.point σ t)
  conj (compactHeightSpectralCoefficient (cuspidalDatumMellinProfile C.Φ f) σ t) *
    (((C.scale : ℂ) * compactHeightLaplace (cuspidalDatumMellinProfile C.Ψ f) (C.target σ t i)) *
      conj ((fam).inducingLeviPairingAt J op ψ k.val))

/-- Dependence on the two shifts is confined to the character factors. -/
def pairing (φ : AdelicGL F N → ℂ) (f : Y → ℂ) (σ : X[C.m]) (y z : Y) : ℂ :=
  ∫ k, ∑ i, ∫ t, C.kernel φ f σ k i t *
    (conj (heightShiftCharacter y (datumMellinExponent C.H
      (shiftedHeightParameter (WithLp.toLp 2 σ) (WithLp.toLp 2 t)))) *
      heightShiftCharacter z (datumMellinExponent C.L (C.target σ t i))) ∂volume ∂dK

end DatumGramContour

variable {S : ∀ i, CuspidalOperatorRealization F (d i)} {φ : AdelicGL F (a + 1) → ℂ}

private theorem projectedDatumPacket_ae (hS : ∀ i, IsTrivialOnSplitCentre (S i))
    (hφ : IsCuspidalDatumSection d hd S φ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hs : HasCompactSupport h)
    (y : Y) : ⇑(projectedDatumPacket F a d hd hS hφ hh hs y) =ᵐ[dG]
      datumPacketOnQuotient F a d hd φ (fun x => h (x - cuspidalDatumCentreProjection d y)) := by
  unfold projectedDatumPacket
  exact MemLp.coeFn_toLp _

set_option maxHeartbeats 5600000 in
theorem exists_datumGramContour_coroot (hS : ∀ i, IsTrivialOnSplitCentre (S i))
    (hφ : IsCuspidalDatumSection d hd S φ) :
    ∃ C : DatumGramContour F a d hd, C.HasCorootChart ∧ ∀ σ, C.Regular σ →
      ∀ {f : Y → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (y z : Y),
      ⟪projectedDatumPacket F a d hd hS hφ hf hs y,
        projectedDatumPacket F a d hd hS hφ hf hs z⟫_ℂ = C.pairing φ f σ y z := by
  classical
  let r := (Fintype.equivFin ((fam).relativeSimpleRoots J)).symm
  obtain ⟨e, e', Φ, Ψ, l, w, c, ret, R, R', u, hrel, _, ho, ho', hi, _, hCoroot, hΦ, hΨ, he, he',
    hm, hw, hr, hu, hgram⟩ := exists_integral_cuspidalDatumPacketGram_coroot (Nat.succ_pos a)
      hS hS hφ hφ hφ.isCuspidalAlong hφ.isCuspidalAlong r r
  obtain ⟨H, hH⟩ := exists_datumHeightLift d hd F Φ hΦ (by
    intro g
    obtain ⟨g, rfl⟩ := (adelicHomeomorph F N).surjective g
    exact ⟨_, (he g).symm⟩)
  obtain ⟨L, hL⟩ := exists_datumHeightLift d hd F Ψ hΨ (by
    intro g
    obtain ⟨g, rfl⟩ := (adelicHomeomorph F N).surjective g
    exact ⟨_, (he' g).symm⟩)
  let C : DatumGramContour F a d hd := ⟨_, r, e, hrel, ho, hi, Φ, Ψ, hΦ, hΨ, he,
    H, L, hH, hL, l, w, c, ret, hm, hw, hr, u, hu, R⟩
  obtain ⟨v, hv, hreg⟩ := relativeRegularParameters_nonempty ((fam).rootPresentation J)
    ((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1
    (fam).maximalSplit.isSplitSubtorus.1 R'
  obtain ⟨τ, rfl⟩ := ho' v hv
  refine ⟨C, ⟨e', ho', hCoroot, he'⟩, ?_⟩
  intro σ hσ f hf hs y z
  have hdiff (x : Y) : ContDiff ℝ (⊤ : ℕ∞) (fun t => f (t - cuspidalDatumCentreProjection d x)) :=
    hf.comp (contDiff_id.sub contDiff_const)
  have hcomp (x : Y) := compactSupport_profile_sub hs (cuspidalDatumCentreProjection d x)
  have hpair := (hgram σ τ hσ hreg (hdiff y) (hcomp y) (hdiff z) (hcomp z)).2
  rw [L2.inner_def]
  refine Eq.trans ?_ (hpair.trans ?_)
  · apply integral_congr_ae
    filter_upwards [projectedDatumPacket_ae F a d hd hS hφ hf hs y,
      projectedDatumPacket_ae F a d hd hS hφ hf hs z] with q hy hz
    rw [hy, hz, RCLike.inner_apply]
    rfl
  · unfold DatumGramContour.pairing
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun k => Finset.sum_congr rfl fun i _ => ?_
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun t => ?_
    dsimp only [DatumGramContour.kernel, DatumGramContour.target, DatumGramContour.point,
      C, compactHeightSpectralCoefficient]
    rw [compactHeightLaplace_datum_translate d H hH, compactHeightLaplace_datum_translate d L hL,
      map_mul]
    have alg (u v s t p q : ℂ) :
        u * v * (s * (t * p) * q) = v * (s * p * q) * (u * t) := by ring
    exact alg _ _ _ _ _ _

set_option maxHeartbeats 5600000 in
theorem exists_datumGramContour (hS : ∀ i, IsTrivialOnSplitCentre (S i))
    (hφ : IsCuspidalDatumSection d hd S φ) :
    ∃ C : DatumGramContour F a d hd, ∀ σ, C.Regular σ →
      ∀ {f : Y → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (y z : Y),
      ⟪projectedDatumPacket F a d hd hS hφ hf hs y,
        projectedDatumPacket F a d hd hS hφ hf hs z⟫_ℂ = C.pairing φ f σ y z := by
  obtain ⟨C, _, h⟩ := exists_datumGramContour_coroot F a d hd hS hφ
  exact ⟨C, h⟩

end Langlands.Global.GeneralLinearResidual
