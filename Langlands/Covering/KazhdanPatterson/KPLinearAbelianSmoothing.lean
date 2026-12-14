import Langlands.Covering.KazhdanPatterson.KPLinearResidualTrace
import Langlands.Global.AdelicCanonicalL2Smoothing
import Langlands.Global.AdelicCanonicalProbabilityMeasure
import Langlands.Analysis.HilbertSchmidtEvaluationProof
import Langlands.Automorphic.GroupSchemeFullAEL2CuspidalSmoothTraceClassReduction
import Langlands.Representation.Unitary.IntegratedConvolutionProof
import Langlands.TraceFormula.IsotypicTrace.RestrictAction

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace CompactlySupported

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic.GroupSchemeFunctions
open Langlands.TraceFormula Langlands.Analysis Langlands.Analysis.OperatorIdeals
open IsotypicTrace RestrictedTensor
set_option maxHeartbeats 1500000

variable {K : Type} [Field K] [NumberField K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hG : IsConnectedReductive G)
local notation "R" => canonicalL2BoundedRightAction hG
local notation "L₂" => Lp ℂ 2 (canonicalMeasure K G)
local notation "A" => AdelicGroupPoints K G
local notation "X" => CanonicalQuotient K G
local notation "dg" => (Measure.haar : Measure A)
variable (P : Submodule ℂ (Lp ℂ 2 (canonicalMeasure K G))) [CompleteSpace P]
  (hP : ∀ a, ∀ x ∈ P, canonicalL2BoundedRightAction hG a x ∈ P)
  (hab : ∀ a b, ∀ x ∈ P, canonicalL2BoundedRightAction hG a (canonicalL2BoundedRightAction hG b x) =
    canonicalL2BoundedRightAction hG b (canonicalL2BoundedRightAction hG a x))
local notation "π" => restrictAction R P hP

omit [CompleteSpace P] in
private theorem abelian_norm (a : A) (x : P) : ‖π a x‖ = ‖x‖ :=
  norm_canonicalL2RightAction hG a x.val

omit [CompleteSpace P] in
private theorem abelian_meas (x : P) : AEStronglyMeasurable (fun a => π a x) dg := by
  have h : Continuous (fun a => π a x) := continuous_induced_rng.mpr
    (continuous_canonicalL2RightAction_orbit hG x.val)
  exact h.aestronglyMeasurable

local notation "B" => integratedIsometricAction dg π (abelian_norm hG P hP) (abelian_meas hG P hP)

private theorem restricted_val (f : A → ℂ) (hf : Integrable f dg) (x : P) :
    (B f hf x : L₂) = canonicalL2IntegratedAction hG f hf x.val := by
  change P.subtypeL (∫ g, f g • π g x ∂dg) = _
  rw [← P.subtypeL.integral_comp_comm (isometricActionIntegrand_integrable dg π
    (abelian_norm hG P hP) (abelian_meas hG P hP) f hf x)]
  rfl

include hP hab in
private theorem smoothing_at_one (f : C_c(A, ℂ)) (hf : Integrable f dg)
    (hcont : ∀ v : L₂, Continuous (canonicalL2Smoothing f v)) (x : P) (a : A) :
    canonicalL2Smoothing f x.val a = canonicalL2Smoothing f (R a x.val) 1 := by
  have hc : π a ∘L B f hf = B f hf ∘L π a :=
    integratedIsometricAction_comm dg π (abelian_norm hG P hP) (abelian_meas hG P hP) f hf (π a)
      (fun b => ContinuousLinearMap.ext fun z => Subtype.ext (hab a b z.val z.property))
  have he : R a (canonicalL2IntegratedAction hG f hf x.val) =
      canonicalL2IntegratedAction hG f hf (R a x.val) := by
    rw [← restricted_val hG P hP f hf x]
    change (π a (B f hf x) : L₂) = canonicalL2IntegratedAction hG f hf (π a x).val
    rw [← restricted_val hG P hP f hf (π a x)]
    exact congrArg Subtype.val (DFunLike.congr_fun hc x)
  have heq : (fun b => canonicalL2Smoothing f x.val (b * a)) = canonicalL2Smoothing f (R a x.val) := by
    refine eq_of_ae_eq_out hG ((hcont _).comp (continuous_id.mul continuous_const)) (hcont _)
      (fun c h b => by simp only [mul_assoc, canonicalL2Smoothing_mul f x.val c h])
      (canonicalL2Smoothing_mul f _) ?_
    have ht := canonicalL2RightAction_ae_eq hG (canonicalL2Smoothing_mul f x.val) a
      (canonicalL2IntegratedAction_ae_eq hG f hf x.val)
    change (R a (canonicalL2IntegratedAction hG f hf x.val) : X → ℂ) =ᵐ[canonicalMeasure K G] _ at ht
    rw [he] at ht
    exact ht.symm.trans (canonicalL2IntegratedAction_ae_eq hG f hf _)
  simpa only [one_mul] using congrFun heq 1

include hP hab in
private theorem abelian_hilbertSchmidt (f : C_c(A, ℂ)) (hf : Integrable f dg) :
    IsHilbertSchmidt (B f hf) := by
  let : IsFiniteMeasure (canonicalMeasure K G) := canonicalMeasure_isFiniteMeasure hG
  obtain ⟨v, hv, hk, -⟩ := exists_canonicalConvolutionKernel hG f
  have he (x : L₂) (a : A) : inner ℂ (v a) x = canonicalL2Smoothing f x a := (hk a x).2
  have hcont (x : L₂) : Continuous (canonicalL2Smoothing f x) := by
    rw [show canonicalL2Smoothing f x = fun a => inner ℂ (v a) x from funext fun a => (he x a).symm]
    exact hv.inner continuous_const
  let k := fun y : X => (innerSL ℂ (v y.out)).comp P.subtypeL
  have hrep (z : P) : ((P.subtypeL ∘L B f hf) z : X → ℂ) =ᵐ[canonicalMeasure K G] fun y => k y z := by
    change ((B f hf z : L₂) : X → ℂ) =ᵐ[canonicalMeasure K G] _
    rw [restricted_val]
    exact (canonicalL2IntegratedAction_ae_eq hG f hf z.val).trans
      (.of_forall fun y => (he z.val y.out).symm)
  have hb (y : X) : ‖k y‖ ≤ ‖v 1‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    change ‖inner ℂ (v y.out) z.val‖ ≤ _
    rw [he, smoothing_at_one hG P hP hab f hf hcont z y.out, ← he]
    exact (norm_inner_le_norm _ _).trans (le_of_eq (congrArg (‖v 1‖ * ·)
      (norm_canonicalL2RightAction hG y.out z.val)))
  obtain ⟨s, b, hs⟩ := (hilbertSchmidtUniformEvaluation.{0,0,0} P X (canonicalMeasure K G)
    (P.subtypeL ∘L B f hf) k ‖v 1‖ (norm_nonneg _) hrep (.of_forall hb)).1
  exact ⟨s, b, hs⟩

include hP hab in
/-- On any closed invariant subspace of the canonical quotient where translations commute,
smooth adelic tests have trace-class compression. -/
theorem kpCanonical_traceClass_of_commuting (f : A → ℂ) (hf : Integrable f dg)
    (ht : IsAdelicTestFunction K G f) :
    IsTraceClass (P.orthogonalProjectionOnto ∘L canonicalIntegratedAction K G hG f hf ∘L P.subtypeL) := by
  obtain ⟨n, φ, ψ, -, hsum⟩ := ht.exists_eq_sum_convolution hG
  have hint : ∀ w : C_c(A, ℂ), Integrable w dg := fun w =>
    w.continuous.integrable_of_hasCompactSupport w.hasCompactSupport
  have hpiece : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      ∃ h : Integrable (fun g => ∫ a, φ j a * ψ j (a⁻¹ * g) ∂dg) dg,
        IsTraceClass (B (fun g => ∫ a, φ j a * ψ j (a⁻¹ * g) ∂dg) h) := by
    intro j _
    obtain ⟨h, heq⟩ := integratedActionConvolution A P dg π (abelian_norm hG P hP)
      (abelian_meas hG P hP) (φ j) (ψ j) (hint _) (hint _)
    refine ⟨h, ?_⟩
    rw [heq]
    exact hilbertSchmidtProductTraceClass _ _ _ _ (abelian_hilbertSchmidt hG P hP hab (ψ j) (hint _))
      (abelian_hilbertSchmidt hG P hP hab (φ j) (hint _))
  obtain ⟨hI, htc⟩ := exists_isTraceClass_integratedIsometricAction_finsetSum dg π
    (abelian_norm hG P hP) (abelian_meas hG P hP) Finset.univ _ hpiece
  have hf' : f = ∑ j, fun g => ∫ a, φ j a * ψ j (a⁻¹ * g) ∂dg := by
    funext g
    rw [hsum g, Finset.sum_apply]
  have he : P.orthogonalProjectionOnto ∘L canonicalIntegratedAction K G hG f hf ∘L P.subtypeL =
      B f hf := compression_integratedIsometricAction R P hP dg (norm_canonicalL2RightAction hG)
        (fun x => (continuous_canonicalL2RightAction_orbit hG x).aestronglyMeasurable)
        (abelian_norm hG P hP) (abelian_meas hG P hP) f hf
  rwa [he, integratedIsometricAction_congr dg π (abelian_norm hG P hP) (abelian_meas hG P hP) hf' hf hI]

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

/-- On the orthogonal complement of the cuspidal subspace inside the rank-two discrete
spectrum, the adelic right translations commute. -/
def KPRankTwoResidualCommutativityStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    let G₂ := GroupScheme.GeneralLinear.groupScheme (Fin (1+1)) (CommRingCat.of F)
    let h₂ := isConnectedReductive_generalLinear F (Fin (1+1))
    let T := canonicalL2BoundedRightAction h₂
    ∀ a b, ∀ x ∈ kpResidualSpace F G₂ parabolicDynamic h₂, T a (T b x) = T b (T a x)


set_option maxHeartbeats 2400000 in
theorem kpRankTwoFixedLevelTraceClass_of_commuting
    (h : KPRankTwoResidualCommutativityStatement) : KPRankTwoFixedLevelTraceClassStatement := by
  apply kpRankTwoFixedLevelTraceClass_of_residual
  intro F _ _ ψ U hU
  let G₂ := GroupScheme.GeneralLinear.groupScheme (Fin (1+1)) (CommRingCat.of F)
  let h₂ := isConnectedReductive_generalLinear F (Fin (1+1))
  exact kpCanonical_traceClass_of_commuting h₂ (kpResidualSpace F G₂ parabolicDynamic h₂)
    (kpResidualSpace_invariant F G₂ parabolicDynamic h₂) (h F) _
    (kpAmbientLevelTensor_integrable F 1 ψ U hU) (kpAmbientLevelTensor_test F 1 ψ U hU)

end Langlands.KazhdanPatterson
