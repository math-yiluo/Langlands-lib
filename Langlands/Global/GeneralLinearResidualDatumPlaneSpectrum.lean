import Langlands.Global.GeneralLinearResidualHigherPacketHeckeProfile
import Langlands.Global.GeneralLinearResidualDatumHeightWeight
import Langlands.Global.GeneralLinearLocalInclusionComparison

/-! # Spherical spectrum of the cuspidal datum section on a Mellin plane -/

noncomputable section
open MeasureTheory Filter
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
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Hecke
open CompletionPadic (padicField)
local notation "A" => AdelicGroupPoints F G
local notation "N" => (a + 1)
variable {b : ℕ} (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)

variable {S : ∀ i, CuspidalOperatorRealization F (d i)} {ψ : AdelicGL F (a + 1) → ℂ}
open GeneralLinearStandardFamily StandardParabolicFamily PrimitiveAdelicHeight
local notation "J" => blockIndex F N (cuspidalDatumShape d hd)
local notation "P" => StandardParabolicFamily.P (family F N) J
local notation "hK" => isIwasawaCompact_p F N J

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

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

variable (v : Langlands.Global.FinitePlace F)
local notation "L" => FiniteLocalGL F N v
local notation "k" => padicField v
local notation "ins" => MonoidHom.comp (ofPlace F G (Sum.inr v))
    (MulEquiv.toMonoidHom (MulEquiv.symm (GroupScheme.GeneralLinear.affinePointsEquiv (Fin N)
      (CommRingCat.of F) (placeCompletion F (Sum.inr v)))))

open Correspondence (sphericalSubgroup)
open CuspidalPairEisenstein.Oneplace UnramifiedTwistHecke
local notation "V" => EuclideanSpace ℝ (Fin m)

/-- Centre the block heights as a linear map. -/
def datumCentreMap : (Fin b → ℝ) →ₗ[ℝ] (Fin b → ℝ) where
  toFun := cuspidalDatumCentreProjection d
  map_add' := cuspidalDatumCentreProjection_add d
  map_smul' c x := by
    simp only [cuspidalDatumCentreProjection, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      RingHom.id_apply, smul_sub, smul_smul, mul_div_assoc]

variable (H : (Fin b → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))

omit [CompactSpace (AdeleQuotient F)] in
private theorem phase_shifted (s t : X) (x : V) :
    heightHeckePhase (shiftedHeightParameter (WithLp.toLp 2 s) (WithLp.toLp 2 t)) (-x) =
      Complex.exp ((inner ℝ (WithLp.toLp 2 s : V) x : ℂ) +
        Complex.I * ((2 * Real.pi * inner ℝ (WithLp.toLp 2 t : V) x : ℝ) : ℂ)) := by
  unfold heightHeckePhase
  congr 1
  simp only [shiftedHeightParameter, PiLp.neg_apply, Complex.ofReal_neg, mul_neg,
    Finset.sum_neg_distrib, neg_neg, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Complex.ofReal_sum, Complex.ofReal_mul]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [CompactSpace (AdeleQuotient F)] in
theorem IsDatumPacketContour.exists_heightMap (hc : IsDatumPacketContour F a d hd ψ e Φ σ) :
    ∃ H' : (Fin b → ℝ) →ₗ[ℝ] V, (∀ g,
      H' (cuspidalDatumHeight d hd (adelicHomeomorph F N g)) = (hK).mellinHeightCoordinates e g) ∧
      ∃ L' : (Fin b → ℝ) →ₗ[ℝ] V, L'.comp Φ = LinearMap.id ∧ H' = L'.comp (datumCentreMap d) := by
  obtain ⟨L', hL⟩ := Φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hc.2.1)
  refine ⟨L'.comp (datumCentreMap d), ?_, L', hL, rfl⟩
  intro g
  change L' (cuspidalDatumCentreProjection d _) = _
  rw [hc.2.2.1, ← LinearMap.comp_apply, hL, LinearMap.id_apply]

variable (hH : ∀ g, H (cuspidalDatumHeight d hd (adelicHomeomorph F (a + 1) g)) =
    (isIwasawaCompact_p F (a + 1) (blockIndex F (a + 1) (cuspidalDatumShape d hd))).mellinHeightCoordinates e g)

omit [CompactSpace (AdeleQuotient F)] in
include hH in
private theorem parameterTwist_eq_heightWeight (t : X) (g : A) :
    IsIwasawaCompact.parameterTwist hK (ψ ∘ adelicHomeomorph F N)
      (realToComplexParameter P (e σ) + imaginaryParameter F P (((2 * Real.pi) • e) t)) g =
      ψ (adelicHomeomorph F N g) * datumHeightWeight d hd H
        (shiftedHeightParameter (WithLp.toLp 2 σ) (WithLp.toLp 2 t)) (adelicHomeomorph F N g) := by
  rw [IsIwasawaCompact.parameterTwist, IsIwasawaCompact.heightPower, datumHeightWeight,
    hH, phase_shifted, imaginaryParameter_eq_I_smul P, map_add, LinearMap.add_apply,
    map_smul, LinearMap.smul_apply, smul_eq_mul, complexParameterPairing_realToComplex,
    complexParameterPairing_realToComplex]
  simp only [LinearMap.smul_apply, map_smul, smul_eq_mul,
    realParameterPairing_eq_inner_mellinHeightCoordinates, Function.comp_apply]

omit [CompactSpace (AdeleQuotient F)] in
private theorem matrix_insertion_datum (x : L) :
    adelicHomeomorph F N ((ins) x) = adelicAt F N v x := by
  let E := GroupScheme.GeneralLinear.affinePointsEquiv (Fin N) (CommRingCat.of F) (placeCompletion F (Sum.inr v))
  refine (adelicHomeomorph_ofPlace F N v (E.symm x)).trans ?_
  exact congrArg (adelicAt F N v) (E.apply_symm_apply x)

/-- Union of the block spectra translated by the contour parameters. -/
def datumPlaneSpectrum (s : ∀ j, Eigenvalues (d j + 1)) (τ t : X) : Eigenvalues N :=
  twistedBlockSpectrum d hd (datumBlockPhase v H
    (shiftedHeightParameter (WithLp.toLp 2 τ) (WithLp.toLp 2 t))) s

open CuspidalPairFunctionalEquation
variable (Q : ∀ i, CuspidalSpectralPresentation.{0,0} (S i))
  (hQ : ∀ i, HasIrreducibleAdmissibleComponents (Q i))

include hQ hH in
theorem hasDatumSectionHeckeSpectrum_of_heightMap (hψ : IsCuspidalDatumSection d hd S ψ)
    (hkψ : ∀ (l : sphericalSubgroup k a) g, ψ (g * adelicAt F N v l.val) = ψ g)
    (hv : ∀ i, v ∉ (Q i).exceptional) :
    HasDatumSectionHeckeSpectrum F a d hd v ψ e σ (datumPlaneSpectrum F a d hd v H
      (fun j => (Q j).spectralSystem.eigenvalues v (hv j)) σ) := by
  intro t g
  let z := shiftedHeightParameter (WithLp.toLp 2 σ) (WithLp.toLp 2 t)
  have hw := isBlockHeckeWeight_datumHeightWeight d hd v H z
  dsimp only
  simp_rw [parameterTwist_eq_heightWeight F a d hd H hH, map_mul, matrix_insertion_datum]
  constructor
  · intro l y
    rw [← mul_assoc, hkψ l, (isBlockHeckeWeight_datumHeightWeight d hd v H _).1 l]
  · intro i
    exact hw.standard_integral d hd v Q hQ hψ hkψ hv _ i

local notation "I₀" => (Σ j, Fin (d j + 1))

include hd in
theorem datumIndex_card : Fintype.card I₀ = N := by
  rw [Fintype.card_sigma]
  simpa only [Fintype.card_fin] using hd

private theorem val_map_sum {α β : Type*} (t : Finset α) (f : α → β) :
    t.val.map f = ∑ x ∈ t, ({f x} : Multiset β) := by
  rw [Finset.sum_eq_multiset_sum]
  exact (Multiset.sum_map_singleton (t.val.map f)).symm.trans (by rw [Multiset.map_map]; rfl)

omit [CompactSpace (AdeleQuotient F)] in
/-- Index the contour spectrum by block and then by entry, retaining multiplicities. -/
theorem datumPlaneSpectrum_ofTuple (u : ∀ j, Fin (d j + 1) → ℂˣ) (τ : X) :
    datumPlaneSpectrum F a d hd v H (fun j => Eigenvalues.ofTuple (u j)) τ =
      datumContourSpectrum a (fun i : I₀ => u i.1 i.2) (datumIndex_card a d hd)
        (fun i => datumBlockDisplacement v H i.1) τ := by
  funext t
  let z := shiftedHeightParameter (WithLp.toLp 2 τ) (WithLp.toLp 2 t)
  apply Subtype.ext
  change (∑ j, (Eigenvalues.scale (datumBlockPhase v H z j) (Eigenvalues.ofTuple (u j)) : Multiset ℂˣ)) =
    (Finset.univ : Finset I₀).val.map (fun i => u i.1 i.2 * datumBlockPhase v H z i.1)
  rw [val_map_sum, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Eigenvalues.scale_ofTuple]
  change (List.ofFn (fun l => datumBlockPhase v H z j * u j l) : Multiset ℂˣ) = _
  rw [← Fin.univ_val_map, val_map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm]

include hQ hH in
/-- At almost all places one tuple per block realizes the contour spectrum
simultaneously for all imaginary parameters and real shifts. -/
theorem eventually_datumContourSpectrum (hψ : IsCuspidalDatumSection d hd S ψ) :
    ∀ᶠ p in cofinite, ∃ (hp : ∀ j, p ∉ (Q j).exceptional) (u : ∀ j, Fin (d j + 1) → ℂˣ),
      (∀ j, Eigenvalues.ofTuple (u j) = (Q j).spectralSystem.eigenvalues p (hp j)) ∧
      ∀ τ, HasDatumSectionHeckeSpectrum F a d hd p ψ e τ
        (datumContourSpectrum a (fun i : I₀ => u i.1 i.2) (datumIndex_card a d hd)
          (fun i => datumBlockDisplacement p H i.1) τ) := by
  have hgood : ∀ᶠ p in cofinite, ∀ j, p ∉ (Q j).exceptional :=
    Filter.eventually_all.mpr fun j => (Q j).exceptional.eventually_cofinite_notMem
  filter_upwards [eventually_datumSection_spherical d hd hψ, hgood] with p hkψ hp
  choose u hu using fun j => Eigenvalues.ofTuple_surjective _ ((Q j).spectralSystem.eigenvalues p (hp j))
  refine ⟨hp, u, hu, fun τ => ?_⟩
  rw [← datumPlaneSpectrum_ofTuple F a d hd p H u τ, funext hu]
  exact hasDatumSectionHeckeSpectrum_of_heightMap F a d hd p H hH Q hQ hψ hkψ hp

end Langlands.Global.GeneralLinearResidual
