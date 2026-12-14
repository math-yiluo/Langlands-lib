import Langlands.Global.GeneralLinearResidualHigherPacketHecke
import Langlands.Global.AdelicHeightPlaneHecke

/-! # A common contour for Hecke translates of cuspidal datum packets -/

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
  {h h' : (Fin b → ℝ) → ℂ}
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
local notation "coord" => (EuclideanSpace ℝ (Fin m) →ₗ[ℝ] (Fin b → ℝ))
local notation "param" => ((Fin m → ℝ) →ₗ[ℝ] RealCharacterParameter F P)

/-- Relative parameters and corresponding projected height coordinates,
with a summable majorant on the shifted contour. -/
def IsDatumPacketContour (ψ : AdelicGL F (a + 1) → ℂ) (e : param) (Φ : coord) (σ : X) : Prop :=
  (∀ u, e u ∈ relativeParameterSpace (F := F) pJ) ∧ Function.Injective Φ ∧
  (∀ g, cuspidalDatumCentreProjection d (cuspidalDatumHeight d hd (adelicHomeomorph F N g)) =
    Φ ((hK).mellinHeightCoordinates e g)) ∧
  (hK).HasHeightPlaneMajorant (ψ ∘ adelicHomeomorph F N) e σ

/-- A single contour works simultaneously for every compact profile of this section. -/
theorem exists_datumPacketContour (hS : ∀ i, IsTrivialOnSplitCentre (S i))
    (hψ : IsCuspidalDatumSection d hd S ψ) :
    ∃ (m : ℕ) (e : (Fin m → ℝ) →ₗ[ℝ] RealCharacterParameter F P)
      (Φ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] (Fin b → ℝ)) (σ : Fin m → ℝ),
      IsDatumPacketContour F a d hd ψ e Φ σ := by
  classical
  let r := (Fintype.equivFin ((fam).relativeSimpleRoots J)).symm
  let : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono
  have hA := hψ.isAutomorphicOn (Nat.succ_pos a) hS (hGL).smoothDimension_spec
  have hρ : IsClosedSubgroup std := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  obtain ⟨R, hR⟩ := (fam).exists_shiftedEisensteinMajorants J hK std (Nat.succ_pos a) hρ hA.1 hA.2.2.2.2
  obtain ⟨lam, hlam⟩ := relativeRegularParameters_nonempty ((fam).rootPresentation J)
    ((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1
    (fam).maximalSplit.isSplitSubtorus.1 R
  obtain ⟨e, x, hRel, hDual, -⟩ := (fam).exists_relativeSplitHeightTransform J r
  obtain ⟨σ, hσ⟩ := (fam).exists_eq_of_relativeSplitDual J r e x x.surjective hRel hDual lam hlam.1
  obtain ⟨Φ, hi, hΦ⟩ := exists_cuspidalDatumCoordinates d hd hK r e x hRel hDual
  refine ⟨_, e, Φ, σ, hRel, hi, hΦ, ?_⟩
  unfold IsIwasawaCompact.HasHeightPlaneMajorant
  rw [hσ]
  exact (hR _ hlam.2).1

variable {e : (Fin m → ℝ) →ₗ[ℝ] RealCharacterParameter F (StandardParabolicFamily.P (family F (a + 1)) (blockIndex F (a + 1) (cuspidalDatumShape d hd)))}
  {Φ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] (Fin b → ℝ)} {σ : Fin m → ℝ}

theorem IsDatumPacketContour.wavePacket (hc : IsDatumPacketContour F a d hd ψ e Φ σ)
    (hS : ∀ i, IsTrivialOnSplitCentre (S i)) (hψ : IsCuspidalDatumSection d hd S ψ)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hs : HasCompactSupport h) :
    (hK).compactHeightWavePacket (ψ ∘ adelicHomeomorph F N) e σ (cuspidalDatumMellinProfile Φ h) =
      datumPacketOnGroup F a d hd ψ h := by
  funext g
  have hA := hψ.isAutomorphicOn (Nat.succ_pos a) hS (hGL).smoothDimension_spec
  refine compactHeightWavePacket_eq_cuspidalDatumPacket d hd hK e Φ hc.2.1 hc.2.2.1 ψ hA.1 hh hs σ g ?_
  obtain ⟨u, hu, hb⟩ := hc.2.2.2 {g} isCompact_singleton
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hb i g (Set.mem_singleton g)) hu

local notation "tw" => fun t : X => IsIwasawaCompact.parameterTwist hK (ψ ∘ adelicHomeomorph F N)
  (realToComplexParameter P (e σ) + imaginaryParameter F P (((2 * Real.pi) • e) t))

/-- A Hecke eigenvalue equation at every frequency gives the corresponding
finite translate difference for the pseudo-Eisenstein packet. -/
theorem IsDatumPacketContour.difference (hc : IsDatumPacketContour F a d hd ψ e Φ σ)
    (hS : ∀ i, IsTrivialOnSplitCentre (S i)) (hψ : IsCuspidalDatumSection d hd S ψ)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hs : HasCompactSupport h)
    (hh' : ContDiff ℝ (⊤ : ℕ∞) h') (hs' : HasCompactSupport h')
    {Idx : Type} (s : Finset Idx) (w : Idx → ℂ) (u : Idx → A) (c : ℂ) (M : X → ℂ)
    (he : ∀ t g, finiteRightTranslateSum s w u ((tw) t) g = M t * (tw) t g)
    (hf : ∀ t, compactHeightSpectralCoefficient (cuspidalDatumMellinProfile Φ h') σ t =
      (M t - c) * compactHeightSpectralCoefficient (cuspidalDatumMellinProfile Φ h) σ t)
    (g : A) : datumPacketOnGroup F a d hd ψ h' g =
      finiteRightTranslateSum s w u (datumPacketOnGroup F a d hd ψ h) g -
        c * datumPacketOnGroup F a d hd ψ h g := by
  have hA := hψ.isAutomorphicOn (Nat.succ_pos a) hS (hGL).smoothDimension_spec
  obtain ⟨hp, hpc⟩ := cuspidalDatumMellinProfile_contDiff_hasCompactSupport hc.2.1 hh hs
  rw [← hc.wavePacket F a d hd hS hψ hh' hs', ← hc.wavePacket F a d hd hS hψ hh hs]
  exact (hK).compactHeightWavePacket_difference_plane (ψ ∘ adelicHomeomorph F N) e σ s w u
    hA.2.1.1 hc.2.2.2 M c he hp hpc hf g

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

/-- The scalar prescribed on a canonical vector can be
subtracted from the local convolution scalar on the twisted section by acting
on the Mellin transform of the test profile. The resulting packet is
orthogonal to the vector. -/
theorem IsDatumPacketContour.pairing_zero (hc : IsDatumPacketContour F a d hd ψ e Φ σ)
    (hS : ∀ i, IsTrivialOnSplitCentre (S i)) (hψ : IsCuspidalDatumSection d hd S ψ)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hs : HasCompactSupport h)
    (hh' : ContDiff ℝ (⊤ : ℕ∞) h') (hs' : HasCompactSupport h')
    {α : Eigenvalues N} {y : H} (hy : HasStandardHeckeScalars v y α)
    (j : Fin (a + 2)) (M : X → ℂ)
    (he : ∀ (t : X) (g : A),
      let B : L → ℂ := fun z => (tw) t (g * (ins) z)
      (∀ (u : sphericalSubgroup k a) z, B (z * (u : L)) = B z) ∧
        (∫ z, standardHeckeElement k a j z * B z ∂sphericalHaar k a) = M t * (tw) t g)
    (hf : ∀ t, compactHeightSpectralCoefficient (cuspidalDatumMellinProfile Φ h') σ t =
      (M t - standardHeckeScalar k α j) * compactHeightSpectralCoefficient (cuspidalDatumMellinProfile Φ h) σ t) :
    datumProfilePairing F a d hd ψ y h' = 0 := by
  refine datumProfilePairing_heckeDifference_zero F a d hd v hS hψ hh hs hh' hs' hy (j := j) ?_
  intro T hT
  refine hc.difference F a d hd hS hψ hh hs hh' hs' Finset.univ T.coefficients
    (fun i => (ins) (T.points i)) (standardHeckeScalar k α j) M ?_ hf
  intro t g
  obtain ⟨hb, hconv⟩ := he t g
  exact (hT (fun z => (tw) t (g * (ins) z)) hb).symm.trans hconv

end Langlands.Global.GeneralLinearResidual
