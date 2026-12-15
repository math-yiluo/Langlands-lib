import Langlands.Global.GeneralLinearResidualDatumGramAverage
import Langlands.Global.AdelicConvergentIntertwiningShift
import Langlands.Global.AdelicCuspidalCompactSliceDecay
import Langlands.Global.AdelicCuspidalPairingConvolution
import Langlands.Global.AdelicParameterTwistCenterFiniteReduction

/-! # Bounded Levi pairings on dominant contours -/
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

variable (F : Type) [Field F] [NumberField F]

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
open RepresentationGrowth
local notation "A" => AdelicGroupPoints F G
local notation "M" => StandardParabolicFamily.M (family F N) J
private local instance : Fintype (relativeWeylGroup (fam).i) :=
  have := ArthurRelative.finite_relativeWeylGroup (fam).connectedReductive (fam).maximalSplit
  Fintype.ofFinite _
private local instance : Mono (CommGroupScheme.groupHom ((fam).f J)).hom.hom.left :=
  ((fam).rootPresentation J).mono_groupHom_f

namespace DatumGramContour
variable {F a d hd} (C : DatumGramContour F a d hd)

/-- Regularity with a specified convergence threshold. -/
def RegularAt (R : ℝ) (σ : X[C.m]) : Prop :=
  ((fam).rootPresentation J).IsRegularParameter
    ((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1
    (fam).maximalSplit.isSplitSubtorus.1 R (realToComplexParameter P (C.e σ))

/-- Scalar Levi factor in a single Weyl term. -/
def leviFactor (φ : AdelicGL F N → ℂ) (σ : X[C.m]) (i : Fin C.l) (k : K) (t : X[C.m]) : ℂ :=
  let ψ := φ ∘ adelicHomeomorph F N
  let op := (hK).intertwiningOperator hK ((fam).iU J) ((fam).l J) ((fam).iU J)
    (C.c i) (C.ret i) (C.w i).val ψ (C.point σ t)
  (fam).inducingLeviPairingAt J op ψ k.val

set_option maxHeartbeats 6500000 in
theorem exists_leviFactor_bounds [CompactSpace (AdeleQuotient F)]
    {S : ∀ j, CuspidalOperatorRealization F (d j)} {φ : AdelicGL F N → ℂ}
    (hS : ∀ j, IsTrivialOnSplitCentre (S j)) (hφ : IsCuspidalDatumSection d hd S φ) :
    ∃ R : ℝ, ∀ σ, C.RegularAt R σ → ∀ i,
      Continuous (fun p : K × X[C.m] => C.leviFactor φ σ i p.1 p.2) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ k t, ‖C.leviFactor φ σ i k t‖ ≤ B := by
  let hJ := isIwasawaCompact_p F N J
  let rho := MatrixRepresentation.standard (Fin N) (CommRingCat.of F)
  have hρ : IsClosedSubgroup rho := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  let hN := Nat.succ_pos a
  let hsmooth := (hGL).smoothDimension_spec
  let test := φ ∘ adelicHomeomorph F N
  have hψ := hφ.isAutomorphicOn hN hS hsmooth
  have hψcusp := hφ.isCuspidalAlong
  let L := AdelicGroupPoints.map F M G ((fam).l J ≫ (fam).p J)
  let H := adelicHeight F G rho
  obtain ⟨R, hR⟩ := (fam).exists_shiftedIntertwiningIntegral_bounds (n := C.m) J J hJ rho hN hρ
    hψ.2.1.1 hψ.1 hψ.2.2.2.2
  refine ⟨R, fun σ hσ i => ?_⟩
  let E (x : X[C.m]) := hJ.intertwiningIntegral ((fam).iU J) ((fam).iU J ≫ (fam).p J)
    (C.w i).val test (C.point σ x)
  obtain ⟨hc, hInvE, D, dE, hD, hdE, hE⟩ := hR _ hσ (C.w i).val (C.c i)
    (C.conjugation i) ((2 * Real.pi) • C.e)
  let hKmax := standardCompactPoints_isMaximalCompact F N
  have hSlice (k : K) := (fam).isLeviCuspForm_inducingCompactSlice J hKmax rho hsmooth hρ hψ hψcusp k
  obtain ⟨B, hB, hRep⟩ := (fam).exists_uniformWeightedBound_of_cuspidalCompactSlices J hKmax
    (isMaximalCompactSubgroup_levi_blockIndex F N (cuspidalDatumShape d hd)) rho hN hsmooth test hψ hSlice dE
  obtain ⟨L₀, hL₀⟩ := (hKmax.1.image (continuous_adelicHeight F G rho hN)).bddAbove
  let L₁ := max L₀ 1
  have hL₁ : 0 ≤ L₁ := zero_le_one.trans (le_max_right _ _)
  have hKheight (k : K) : H k.val ≤ L₁ :=
    (hL₀ ⟨k.val, k.property, rfl⟩).trans (le_max_left _ _)
  have hH (g : A) : 0 ≤ H g := zero_le_one.trans (one_le_adelicHeight F G rho hN g)
  let U (k : K) (x : X[C.m]) := (fam).leviPairingIntegrand J (E x) k.val ((fam).leviFibre J test k.val)
  let dM := normOneRationalQuotientHaarMeasure F M
  let : IsFiniteMeasure dM :=
    connectedReductiveFiniteVolume F M ((fam).isCompatible J).levi.isConnectedReductive
  have hPair (k : K) (x : X[C.m]) : C.leviFactor φ σ i k x = ∫ q, U k x q ∂dM := by
    let ν := weylParameter ((fam).l J) (C.c i) (C.ret i) (C.point σ x)
    have hOne : hJ.heightPower ν k.val = 1 := by
      simpa only [one_mul, hJ.heightPower_one] using hJ.heightPower_mul_right ν 1 k.property
    let op := hJ.intertwiningOperator hJ ((fam).iU J) ((fam).l J) ((fam).iU J)
      (C.c i) (C.ret i) (C.w i).val test (C.point σ x)
    have hTwist : hJ.parameterTwist op ν = E x := funext fun g =>
      hJ.parameterTwist_intertwiningOperator hJ ((fam).iU J) ((fam).l J) ((fam).iU J)
        (C.c i) (C.ret i) (C.w i).val test (C.point σ x) g
    change (∫ q, (fam).leviPairingIntegrand J op k.val ((fam).leviFibre J test k.val) q ∂dM) = _
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro q
    unfold U
    rw [← hTwist]
    simp only [StandardParabolicFamily.leviPairingIntegrand, IsIwasawaCompact.parameterTwist,
      (fam).heightPower_normOneLevi_mul_self J hJ, hOne, mul_one]
  have hbound (k : K) (x : X[C.m]) (q : NormOneRationalQuotient F M) :
      ‖U k x q‖ ≤ D * L₁ ^ dE * B := by
    unfold U
    obtain ⟨m, hm, hmW⟩ := hRep q
    rw [← hm, (fam).leviPairingIntegrand_mk_of_leviInvariant J (f := E x) (ψ := (fam).leviFibre J test k.val)
      (fun v g => hInvE x _ ⟨v, rfl⟩ g) (hSlice k).1.1, norm_mul, Complex.norm_conj]
    change ‖E x (L m.val * k.val)‖ * ‖test (L m.val * k.val)‖ ≤ D * L₁ ^ dE * B
    have hProd : H (L m.val * k.val) ^ dE ≤ H (L m.val) ^ dE * L₁ ^ dE := by
      rw [← Real.mul_rpow (hH _) hL₁]
      exact Real.rpow_le_rpow (hH _)
        ((adelicHeight_mul_le F G rho hN _ _).trans
          (mul_le_mul_of_nonneg_left (hKheight k) (hH _))) hdE
    calc
      _ ≤ D * (H (L m.val) ^ dE * L₁ ^ dE) * ‖test (L m.val * k.val)‖ :=
        mul_le_mul_of_nonneg_right ((hE x _).trans (mul_le_mul_of_nonneg_left hProd hD)) (norm_nonneg _)
      _ = D * L₁ ^ dE * (‖test (L m.val * k.val)‖ * H (L m.val) ^ dE) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmW k) (by positivity)
  constructor
  · simp_rw [hPair]
    letI : SecondCountableTopology K := inferInstanceAs (SecondCountableTopology (K : Set A))
    apply continuous_of_dominated (bound := fun _ => D * L₁ ^ dE * B)
    · intro p
      exact ((fam).continuous_leviPairingIntegrand J
        (hc.comp (continuous_const.prodMk continuous_id))
        (fun v g => hInvE p.2 _ ⟨v, rfl⟩ g)
        (hψ.2.1.1.comp (L.continuous.mul continuous_const))
        (hSlice p.1).1.1 p.1.val).aestronglyMeasurable
    · exact fun p => Filter.Eventually.of_forall (hbound p.1 p.2)
    · exact integrable_const _
    · apply Filter.Eventually.of_forall
      intro q
      have hg : Continuous (fun p : K × X[C.m] => L q.out.val * p.1.val) :=
        continuous_const.mul (continuous_subtype_val.comp continuous_fst)
      exact (hc.comp (continuous_snd.prodMk hg)).mul (hψ.2.1.1.comp hg).star
  · refine ⟨D * L₁ ^ dE * B * dM.real Set.univ, by positivity, fun k t => ?_⟩
    rw [hPair]
    exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (hbound k t))

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
