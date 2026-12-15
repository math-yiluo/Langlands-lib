import Langlands.Analysis.ConvolutionSchur
import Langlands.Analysis.NormalizedAverageApproximation
import Langlands.Representation.Unitary.IntegratedOperator
import Langlands.Covering.CentralCoverConvolutionCenterCommutation
import Langlands.Covering.CentralCoverSmoothRightTranslation
import Langlands.Covering.CentralCoverWeightedChamberLocalIntegrability
import Langlands.Covering.CentralCoverLocalizedConvolution

/-! # Central derivatives of integrated tests in unitary representations of covers -/

noncomputable section
universe u v w
open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped Classical CategoryTheory.MonObj InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.Covering.CentralCover
open Langlands.GroupScheme Langlands.Global AdelicGroupPoints Langlands.Analysis
open Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {d : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local notation "Test" => {k : E → ℂ // IsCoverTestFunction π k}
local notation "μ" => coverHaarMeasure hπ
local notation "R" => coverRightConvolution hπ

/-- Differentiation of a test kernel for the right convolution convention. -/
def derivativeTest (Z : AdelicEnvelopingCenter F G hs) (k : Test) : Test :=
  ⟨coverConvolutionKernelDerivative hπ hc k.property Z.val,
    (coverConvolutionKernelDerivative_testFunction d hs hc hπ k.property Z.val).1⟩

local notation "D" => derivativeTest hπ hs hc

theorem derivativeTest_convolution (hG : IsConnectedReductive G)
    (Z : AdelicEnvelopingCenter F G hs) (k : Test) {f : E → ℂ} (hf : IsSmoothFunction π f) :
    R (D Z k).val f = R k.val (coverEnvelopingValue hc hf Z.val) := by
  let := hπ.t2Space
  let := hπ.locallyCompactSpace
  let := isHaarMeasure_coverHaarMeasure hπ
  obtain ⟨hsm,hd⟩ := (coverRightConvolutionDifferentiation d hs hc hπ k.property
    hf.1.locallyIntegrable).2
  obtain ⟨_,he⟩ := coverConvolutionCenterCommutation hπ hs hc hG _ f k.property hf
  exact (hd Z.val).symm.trans (he Z)

theorem derivativeTest_translated_convolution (hG : IsConnectedReductive G)
    (Z : AdelicEnvelopingCenter F G hs) (k l : Test) (b : E) {f : E → ℂ} (hf : Continuous f) :
    R (D Z k).val (fun x => R l.val f (x*b)) =
      R k.val (fun x => R (D Z l).val f (x*b)) := by
  let := hπ.t2Space
  let := hπ.locallyCompactSpace
  let := isHaarMeasure_coverHaarMeasure hπ
  obtain ⟨hsm,hd⟩ := (coverRightConvolutionDifferentiation d hs hc hπ l.property
    hf.locallyIntegrable).2
  rw [derivativeTest_convolution hπ hs hc hG Z k (hsm.rightTranslate hπ b)]
  apply congrArg (R k.val)
  funext x
  exact (coverEnvelopingValue_rightTranslate_center hc hG hπ hsm Z b x).trans
    (congrFun (hd Z.val) (x*b))

/-- Recover the pointwise central equation from all the differentiated tests. -/
theorem coverEnvelopingValue_of_derivativeTest (hG : IsConnectedReductive G)
    (Z : AdelicEnvelopingCenter F G hs) {f : E → ℂ} (hf : IsSmoothFunction π f)
    (a : ℂ) (he : ∀ k : Test, R (D Z k).val f = a • R k.val f) :
    coverEnvelopingValue hc hf Z.val = a • f := by
  let v := coverEnvelopingValue hc hf Z.val
  let w := a • f
  have hv : Continuous v := (coverEnvelopingValue_smooth hc hπ hf Z.val).1
  have hw : Continuous w := continuous_const.smul hf.1
  have h (k : Test) : R k.val v = R k.val w := by
    rw [show R k.val v = _ from (derivativeTest_convolution hπ hs hc hG Z k hf).symm,he]
    funext x
    change a * (∫ g, k.val g * f (x*g) ∂μ) = ∫ g, k.val g * (a * f (x*g)) ∂μ
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => mul_left_comm _ _ _)
  funext x
  change v x = w x
  by_contra hne
  have hpos := norm_sub_pos_iff.mpr hne
  let u : Fin 2 → C(E, ℂ) := ![⟨v,hv⟩,⟨w,hw⟩]
  obtain ⟨k,hk,_,hk'⟩ := exists_coverRightConvolution_approximation_in_nhds hπ hs u
    (V := Set.univ) Filter.univ_mem (isCompact_singleton (x := x)) (div_pos hpos (by norm_num : (0 : ℝ) < 3))
  have hv' : ‖R k v x - v x‖ ≤ ‖v x - w x‖ / 3 := hk' 0 x rfl
  have hw' : ‖R k w x - w x‖ ≤ ‖v x - w x‖ / 3 := hk' 1 x rfl
  rw [show R k v = R k w from h ⟨k,hk⟩,norm_sub_rev] at hv'
  have htri := dist_triangle (v x) (R k w x) (w x)
  simp only [dist_eq_norm] at htri
  linarith

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (ρ : E →* (H →L[ℂ] H)) (hn : ∀ g x, ‖ρ g x‖ = ‖x‖)
  (hcont : ∀ x, Continuous fun g => ρ g x)

private theorem test_integrable (k : Test) : Integrable k.val μ := by
  let := hπ.t2Space
  let := hπ.locallyCompactSpace
  let := isHaarMeasure_coverHaarMeasure hπ
  exact k.property.1.1.integrable_of_hasCompactSupport k.property.2.1

omit [CompleteSpace H] in
private theorem orbit_measurable (hcont : ∀ x, Continuous fun g => ρ g x) (x : H) :
    AEStronglyMeasurable (fun g => ρ g x) μ := by
  let := hπ.secondCountableTopology
  exact (hcont x).aestronglyMeasurable

/-- The integrated test operator in a continuous isometric representation. -/
def integratedCoverTest (k : Test) : H →L[ℂ] H :=
  integratedIsometricAction μ ρ hn (orbit_measurable hπ ρ hcont) k.val (test_integrable hπ k)

local notation "T" => integratedCoverTest hπ ρ hn hcont
local notation "coef" => (fun (y x : H) (b : E) => ⟪y,ρ b x⟫_ℂ)

theorem integratedCoverTest_coefficient (k : Test) (x y : H) :
    coef y (T k x) = R k.val (coef y x) := by
  funext b
  have hi := isometricActionIntegrand_integrable μ ρ hn (orbit_measurable hπ ρ hcont)
    k.val (test_integrable hπ k) x
  change ⟪y,ρ b (∫ g, k.val g • ρ g x ∂μ)⟫_ℂ = _
  rw [← (ρ b).integral_comp_comm hi,← integral_inner ((ρ b).integrable_comp hi)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun g => by
    change ⟪y,ρ b (k.val g • ρ g x)⟫_ℂ = k.val g * ⟪y,ρ (b*g) x⟫_ℂ
    rw [map_smul,inner_smul_right,map_mul]; rfl

theorem integratedCoverTest_derivative (hG : IsConnectedReductive G)
    (Z : AdelicEnvelopingCenter F G hs) (k l : Test) (b : E) (x : H) :
    T (D Z k) (ρ b (T l x)) = T k (ρ b (T (D Z l) x)) := by
  apply ext_inner_left ℂ
  intro y
  have h (a : Test) : coef y (ρ b (T a x)) = fun g => R a.val (coef y x) (g*b) := by
    rw [← integratedCoverTest_coefficient hπ ρ hn hcont]
    funext g
    change ⟪y,ρ g (ρ b (T a x))⟫_ℂ = ⟪y,ρ (g*b) (T a x)⟫_ℂ
    rw [map_mul]; rfl
  have e : coef y (T (D Z k) (ρ b (T l x))) = coef y (T k (ρ b (T (D Z l) x))) := by
    rw [integratedCoverTest_coefficient hπ ρ hn hcont,
      integratedCoverTest_coefficient hπ ρ hn hcont,h,h]
    exact derivativeTest_translated_convolution hπ hs hc hG Z k l b
      (continuous_const.inner (hcont x))
  simpa only [map_one,one_apply_eq_self] using congrFun e 1

theorem exists_integratedCoverTest_scalar (hG : IsConnectedReductive G)
    (Z : AdelicEnvelopingCenter F G hs) (hu : ∀ g x y, ⟪ρ g x,ρ g y⟫_ℂ = ⟪x,y⟫_ℂ)
    (X : Submodule ℂ H) (hX : IsClosed (X : Set H)) (hne : X ≠ ⊥)
    (hsX : ∀ g, ∀ x ∈ X, ρ g x ∈ X)
    (hi : ∀ W : Submodule ℂ H, W ≤ X → IsClosed (W : Set H) →
      (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = X) :
    ∃ a : ℂ, ∀ k, ∀ x ∈ X, T (D Z k) x = a • T k x := by
  apply exists_convolution_scalar_on ρ T (D Z) hu
    (integratedCoverTest_derivative hπ hs hc ρ hn hcont hG Z) X hX hne hsX hi
  intro k x hx
  exact NormalizedAverage.integral_mem_of_isClosed X hX
    (isometricActionIntegrand_integrable μ ρ hn (orbit_measurable hπ ρ hcont) k.val
      (test_integrable hπ k) x) (fun g => X.smul_mem _ (hsX g x hx))

end Langlands.Covering.CentralCover
