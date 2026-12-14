import Langlands.Global.GeneralLinearResidualHigherPacketContour
import Langlands.Global.GeneralLinearResidualHeightHeckeProfile

/-! # Hecke differences for projected cuspidal datum profiles -/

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
open CuspidalPairPoles (IsTrivialOnSplitCentre)


variable (a : ℕ)
local notation "G" => groupScheme (Fin (a + 1)) (CommRingCat.of F)
local notation "hGL" => isConnectedReductive_generalLinear F (Fin (a + 1))
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Hecke
open CompletionPadic (padicField)
local notation "A" => AdelicGroupPoints F G
local notation "N" => (a + 1)
variable {b : ℕ} (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)

variable {S : ∀ i, CuspidalOperatorRealization F (d i)} {ψ : AdelicGL F (a + 1) → ℂ}
  {h : (Fin b → ℝ) → ℂ}
open GeneralLinearStandardFamily StandardParabolicFamily PrimitiveAdelicHeight
local notation "fam" => family F N
local notation "J" => blockIndex F N (cuspidalDatumShape d hd)
local notation "P" => StandardParabolicFamily.P (family F N) J
local notation "pJ" => StandardParabolicFamily.p (family F N) J
local notation "hK" => isIwasawaCompact_p F N J
local notation "std" => MatrixRepresentation.standard (Fin N) (CommRingCat.of F)

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
private local instance : Fintype (relativeWeylGroup (fam).i) :=
  have := ArthurRelative.finite_relativeWeylGroup (fam).connectedReductive (fam).maximalSplit
  Fintype.ofFinite _
private local instance : Mono (CommGroupScheme.groupHom ((fam).f J)).hom.hom.left :=
  ((fam).rootPresentation J).mono_groupHom_f

variable {m : ℕ}
local notation "X" => (Fin m → ℝ)
variable {e : (Fin m → ℝ) →ₗ[ℝ] RealCharacterParameter F (StandardParabolicFamily.P (family F (a + 1)) (blockIndex F (a + 1) (cuspidalDatumShape d hd)))}
  {Φ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] (Fin b → ℝ)} {σ : Fin m → ℝ}
private local instance (p : Langlands.Global.FinitePlace F) (n : ℕ) :
    TopologicalSpace (FiniteLocalGL F n p) :=
  (padicField p).canonicalGeneralLinearTopology n
private local instance (p : Langlands.Global.FinitePlace F) (n : ℕ) :
    IsTopologicalGroup (FiniteLocalGL F n p) :=
  (padicField p).canonicalGeneralLinearTopologicalGroup n
private local instance (p : Langlands.Global.FinitePlace F) (n : ℕ) :
    MeasurableSpace (FiniteLocalGL F n p) := borel _
private local instance (p : Langlands.Global.FinitePlace F) (n : ℕ) :
    BorelSpace (FiniteLocalGL F n p) := ⟨rfl⟩
private local instance (p : Langlands.Global.FinitePlace F) (r : ℕ) :
    (sphericalHaar (padicField p) r).IsHaarMeasure := sphericalHaar_isHaar (padicField p) r

variable (v : Langlands.Global.FinitePlace F)
local notation "L" => FiniteLocalGL F N v
local notation "k" => padicField v
local notation "ins" => MonoidHom.comp (ofPlace F G (Sum.inr v))
    (MulEquiv.toMonoidHom (MulEquiv.symm (GroupScheme.GeneralLinear.affinePointsEquiv (Fin N)
      (CommRingCat.of F) (placeCompletion F (Sum.inr v)))))

open Correspondence (sphericalSubgroup)
local notation "H" => Lp ℂ 2 (canonicalMeasure F G)

variable {B : Type} [Fintype B] (u : B → ℂˣ) (hu : Fintype.card B = a + 1)
  (Y : B → EuclideanSpace ℝ (Fin m))

/-- The expected local spectrum along a shifted plane, determined by the
base multiset with its indexed real displacements. -/
def datumContourSpectrum (σ t : Fin m → ℝ) : Eigenvalues N :=
  heightHeckeSpectrum u hu Y (shiftedHeightParameter (WithLp.toLp 2 σ) (WithLp.toLp 2 t))

/-- The local convolution identity for the twisted section on a given plane. -/
def HasDatumSectionHeckeSpectrum (ψ : AdelicGL F N → ℂ) (e : X →ₗ[ℝ] RealCharacterParameter F P)
    (σ : X) (β : X → Eigenvalues N) : Prop :=
  ∀ (t : X) (g : A),
    let tw := IsIwasawaCompact.parameterTwist hK (ψ ∘ adelicHomeomorph F N)
      (realToComplexParameter P (e σ) + imaginaryParameter F P (((2 * Real.pi) • e) t))
    let f : L → ℂ := fun z => tw (g * (ins) z)
    (∀ (w : sphericalSubgroup k a) z, f (z * (w : L)) = f z) ∧
      ∀ i, (∫ z, standardHeckeElement k a i z * f z ∂sphericalHaar k a) =
        standardHeckeScalar k (β t) i * tw g

/-- A local convolution identity implies the vanishing of the pairing for
an explicit translation difference on the projected height space. -/
theorem IsDatumPacketContour.heckeProfile_zero [DecidableEq B]
    (hc : IsDatumPacketContour F a d hd ψ e Φ σ)
    (hS : ∀ i, IsTrivialOnSplitCentre (S i)) (hψ : IsCuspidalDatumSection d hd S ψ)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hs : HasCompactSupport h)
    {α : Eigenvalues N} {y : H} (hy : HasStandardHeckeScalars v y α)
    (he : HasDatumSectionHeckeSpectrum F a d hd v ψ e σ (datumContourSpectrum a u hu Y σ))
    (i : Fin (a + 2)) :
    datumProfilePairing F a d hd ψ y (heightHeckeProfile u k α (Φ ∘ Y) i h) = 0 := by
  refine hc.pairing_zero F a d hd v hS hψ hh hs (contDiff_heightHeckeProfile _ _ _ _ _ hh)
    (hasCompactSupport_heightHeckeProfile _ _ _ _ _ hs) hy i
    (fun t => standardHeckeScalar k (datumContourSpectrum a u hu Y σ t) i)
    (fun t g => ⟨(he t g).1, (he t g).2 i⟩) ?_
  intro t
  obtain ⟨hp, hpc⟩ := cuspidalDatumMellinProfile_contDiff_hasCompactSupport hc.2.1 hh hs
  change compactHeightSpectralCoefficient (heightHeckeProfile u k α (Φ ∘ Y) i h ∘ Φ) σ t = _
  rw [heightHeckeProfile_comp]
  exact compactHeightLaplace_heightHeckeProfile u k α hu Y i hp.continuous hpc
    (shiftedHeightParameter (WithLp.toLp 2 σ) (WithLp.toLp 2 t))

open Filter
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)

set_option maxHeartbeats 4500000 in
/-- The nonzero pairing and its contour can be fixed before the good place,
the section spectrum, and all test profiles for the difference equations. -/
theorem exists_datumProfilePairing_heckeRelations
    {W : Submodule ℂ H} {U : IrreducibleOperatorSubquotient F a} {j : U.Space →ₗ[ℂ] H}
    (hj : IsCanonicalL2SummandRealization W U j)
    (hW : IsIrreducibleSubrepresentation (canonicalL2RightAction F G centralSplitTorusCharacter hGL) W)
    {l : ℕ} {n : Fin l → ℕ} {hn : ∑ i, (n i + 1) = N}
    {V : ∀ i, CuspidalOperatorRealization F (n i)}
    (R : ∀ i, CuspidalSpectralPresentation.{0,0} (V i))
    (hR : ∀ i, HasIrreducibleAdmissibleComponents (R i)) (hU : IsFiniteInducedConstituent hn R hR U)
    (hne : HasHigherPacketDetection F a W) :
    ∃ (r : ℕ) (D : Fin r → ℕ) (hD : ∑ i, (D i + 1) = N)
      (T : ∀ i, CuspidalOperatorRealization F (D i)) (x : U.Space)
      (φ : AdelicGL F N → ℂ) (f : (Fin r → ℝ) → ℂ)
      (s : ℕ) (E : (Fin s → ℝ) →ₗ[ℝ] RealCharacterParameter F
        (StandardParabolicFamily.P (family F N) (blockIndex F N (cuspidalDatumShape D hD))))
      (Ψ : EuclideanSpace ℝ (Fin s) →ₗ[ℝ] (Fin r → ℝ)) (τ : Fin s → ℝ),
      3 ≤ r ∧ (∀ i, IsTrivialOnSplitCentre (T i)) ∧ IsCuspidalDatumSection D hD T φ ∧
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ datumProfilePairing F a D hD φ (j x) f ≠ 0 ∧
      IsDatumPacketContour F a D hD φ E Ψ τ ∧
      ∀ᶠ p in cofinite, ∃ (hp : p ∉ (SpectralSystem.finiteSum (fun i => (R i).spectralSystem)).exceptional)
        (α : Eigenvalues N),
        (α : Multiset ℂˣ) = ∑ i, ((R i).spectralSystem.eigenvalues p
          (SpectralSystem.not_mem_exceptional (fun l => (R l).spectralSystem) p hp i) : Multiset ℂˣ) ∧
        ∀ (I : Type) [Fintype I] [DecidableEq I] (w : I → ℂˣ) (hw : Fintype.card I = N)
          (Z : I → EuclideanSpace ℝ (Fin s)),
          HasDatumSectionHeckeSpectrum F a D hD p φ E τ (datumContourSpectrum a w hw Z τ) →
          ∀ (i : Fin (a + 2)) (g : (Fin r → ℝ) → ℂ), ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
          datumProfilePairing F a D hD φ (j x) (heightHeckeProfile w (padicField p) α (Ψ ∘ Z) i g) = 0 := by
  obtain ⟨r, D, hD, T, x, φ, f, hr, hT, hφ, hf, hs, hne'⟩ :=
    exists_datumProfilePairing_of_higherPacketDetection F a hj hne
  obtain ⟨s, E, Ψ, τ, hc⟩ := exists_datumPacketContour F a D hD hT hφ
  refine ⟨r, D, hD, T, x, φ, f, s, E, Ψ, τ, hr, hT, hφ, hf, hs, hne', hc, ?_⟩
  filter_upwards [hj.eventually_hasStandardHeckeScalars hW R hR hU x,
    (SpectralSystem.finiteSum (fun i => (R i).spectralSystem)).exceptional.eventually_cofinite_notMem]
    with p he hp
  obtain ⟨α, ha, hy⟩ := he hp
  refine ⟨hp, α, ha, ?_⟩
  intro I _ _ w hw Z hZ i g hg hgs
  exact hc.heckeProfile_zero F a D hD p w hw Z hT hφ hg hgs hy hZ i

end Langlands.Global.GeneralLinearResidual
