import Langlands.Stabilization.Local.WeightedReal.ContinuedWeight
import Langlands.Stabilization.Local.WeightedReal.PairedNormalizationProof
import Langlands.TraceFormula.Ordinary.WeightedCharacter.OperatorNormalizationProof
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Analyticity of continued weights on compact types -/

noncomputable section

open Filter Langlands.GMFamily Langlands.TraceFormula.Ordinary.WeightedCharacter
open TraceChambers OperatorNormalization BanachWeight
open scoped Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

namespace ContinuedWeight

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private def realAdjoint [CompleteSpace H] [CompleteSpace K] : (H →L[ℂ] K) →L[ℝ] K →L[ℂ] H where
  toFun := ContinuousLinearMap.adjoint
  map_add' := map_add _
  map_smul' c T := by
    simp only [RingHom.id_apply, ← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal]
  cont := ContinuousLinearMap.adjoint.continuous

section Analytic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

private theorem compose {f : X → K →L[ℂ] G} {g : X → H →L[ℂ] K}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => (f y).comp (g y)) x := by
  let B := (ContinuousLinearMap.compL ℂ H K G).bilinearRestrictScalars ℝ
  exact (B.analyticAt_bilinear _).comp (hf.prod hg)

variable [FiniteDimensional ℂ H]

private theorem forward_analytic (N : X → H ≃ₗᵢ[ℂ] K)
    (h : ∀ z, AnalyticAt ℝ (fun y => N y z) x) :
    AnalyticAt ℝ (fun y => (N y).toLinearIsometry.toContinuousLinearMap) x := by
  let b := Module.finBasis ℂ H
  let L := fun i => (ContinuousLinearMap.smulRightL ℂ H K
    (b.coord i).toContinuousLinearMap).restrictScalars ℝ
  have he : (fun y => (N y).toLinearIsometry.toContinuousLinearMap) =
      fun y => ∑ i, L i (N y (b i)) := by
    funext y
    apply ContinuousLinearMap.ext
    intro z
    rw [_root_.sum_apply]
    change N y z = ∑ i, b.repr z i • N y (b i)
    simpa only [_root_.map_sum, map_smul] using congrArg (N y) (b.sum_repr z).symm
  rw [he]
  exact Finset.analyticAt_fun_sum _ fun i _ => ((L i).analyticAt _).comp (h (b i))

private theorem inverse_analytic (N : X → H ≃ₗᵢ[ℂ] K)
    (h : ∀ z, AnalyticAt ℝ (fun y => N y z) x) :
    AnalyticAt ℝ (fun y => (N y).symm.toLinearIsometry.toContinuousLinearMap) x := by
  let := FiniteDimensional.complete ℂ H
  let := FiniteDimensional.of_surjective (N x).toLinearEquiv.toLinearMap (N x).surjective
  let := FiniteDimensional.complete ℂ K
  have he : (fun y => (N y).symm.toLinearIsometry.toContinuousLinearMap) =
      (realAdjoint (H := H) (K := K)) ∘ (fun y => (N y).toLinearIsometry.toContinuousLinearMap) :=
    funext fun y => (N y).adjoint_eq_symm.symm
  rw [he]
  exact (realAdjoint.analyticAt _).comp (forward_analytic N h)

private theorem from_dual {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] (W : X → F)
    (h : ∀ L : StrongDual ℂ F, AnalyticAt ℝ (fun y => L (W y)) x) : AnalyticAt ℝ W x := by
  let b := Module.finBasis ℂ F
  have he : W = fun y => ∑ i, (b.coord i).toContinuousLinearMap (W y) • b i :=
    funext fun y => (b.sum_repr (W y)).symm
  rw [he]
  exact Finset.analyticAt_fun_sum _ fun i _ => (h _).smul analyticAt_const

private theorem trace {f g : X → H →L[ℂ] H}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => weightedBlock (f y) (g y)) x := by
  let t : (H →L[ℂ] H) →ₗ[ℂ] ℂ := (LinearMap.trace ℂ H).comp (ContinuousLinearMap.coeLM ℂ)
  exact ((t.toContinuousLinearMap.restrictScalars ℝ).analyticAt _).comp (compose hf hg)

end Analytic

section Chambers

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E} [FiniteDimensional ℂ H]
  {Y : Finset E → Type w} [∀ S, NormedAddCommGroup (Y S)] [∀ S, InnerProductSpace ℂ (Y S)]
  {N : ∀ S, StrongDual ℝ a → H ≃ₗᵢ[ℂ] Y S}
  (hN : RankOneTransitions R a N)
  (han : ∀ S ∈ parabolics R a, ∀ z, AnalyticOnNhd ℝ (fun x => N S x z) Set.univ)

include han in
private theorem joint (S : Finset E) (hS : S ∈ parabolics R a) (x : StrongDual ℝ a) :
    AnalyticAt ℝ (fun p : StrongDual ℝ a × StrongDual ℝ a => shift a N p.1 S p.2) (x, 0) := by
  have h1 : AnalyticAt ℝ (fun p : StrongDual ℝ a × StrongDual ℝ a => p.1) (x, 0) := analyticAt_fst
  have h2 : AnalyticAt ℝ (fun p : StrongDual ℝ a × StrongDual ℝ a => p.2) (x, 0) := analyticAt_snd
  have hh (y : StrongDual ℝ a) (z : H) := han S hS z y (Set.mem_univ _)
  exact compose ((inverse_analytic (N S) (hh _)).comp h1)
    ((forward_analytic (N S) (hh _)).comp (h1.add h2))

include han in
private theorem shifted (x : StrongDual ℝ a) (S : Finset E) (hS : S ∈ parabolics R a) :
    AnalyticAt ℝ (block a N x 1 1 S) 0 := by
  have hx : AnalyticAt ℝ (fun t : StrongDual ℝ a => (x, t)) 0 := analyticAt_const.prod analyticAt_id
  exact (joint han S hS x).comp_of_eq hx rfl

include han hN in
private theorem scalar (L : StrongDual ℂ (H →L[ℂ] H)) :
    AnalyticChambers R a (fun x S Λ => L (shift a N x S Λ)) := by
  intro x
  refine ⟨IsFamilyGerm.of_analytic ?_ ?_, fun S hS => ?_⟩
  · intro S hS
    exact ((L.restrictScalars ℝ).analyticAt _).comp (shifted han x S hS)
  · refine Eventually.of_forall fun Λ S hS T hT v hv hw => ?_
    exact congrArg L (hN.wall x hS hT hv hw)
  · exact ((L.restrictScalars ℝ).analyticAt _).comp (joint han S hS x)

include hN han in
private theorem analytic_weight (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {A : Finset E} (hA : A ⊆ R) (hn : ∀ α ∈ A, restrictedRoot a α ≠ 0)
    {r s : E → ℂ → ℂ} (hop : ∀ α ∈ A, IsOppositePair (r α) (s α))
    (ht : ∀ x, Tendsto (weightedSum R a (canonicalBlock a A r s N x 1 1))
      (𝓝[regular R a] 0) (𝓝 (continuedWeight R a A r s N x))) :
    AnalyticOnNhd ℝ (continuedWeight R a A r s N) Set.univ := by
  intro x hx
  apply from_dual
  intro L
  let T := fun y S Λ => L (shift a N y S Λ)
  obtain ⟨_, _, hc, hac, _⟩ := axisContinuation R a hR ha A hA hn r s hop T (scalar hN han L)
  have he : (fun y => L (continuedWeight R a A r s N y)) = canonicalWeight R a A r s T := by
    funext y
    apply HasWeight.unique _ (hc y) hR ha
    have hproj : (L ∘ weightedSum R a (canonicalBlock a A r s N y 1 1)) =
        cM R a (canonicalFamily a A r s T y) := by
      funext Λ
      rw [Function.comp_apply, map_weightedSum]
      congr 2
      funext S Δ
      simp only [canonicalBlock, canonicalFamily, correct, mul_one, map_smul, smul_eq_mul, T]
      rfl
    have hlim := (L.continuous.tendsto _).comp (ht y)
    rw [hproj] at hlim
    exact hlim
  rw [he]
  exact hac x hx

end Chambers

end ContinuedWeight

open ContinuedWeight PairedNormalization in
/-- The analytic continuation determined by the values of the paired formula. -/
theorem continuedWeight_spec : ContinuedWeightStatement.{u,v,w} := by
  intro E _ _ _ R a hR ha A hA hn r s hop H _ _ _ K _ _ N hN han W J J'
  let := FiniteDimensional.complete ℂ H
  have hlim (x : StrongDual ℝ a) :=
    operatorNormalization R a hR ha A hA hn r s hop N hN x 1 1 (shifted han x)
  have hd : Dense (regularAxis a A r s) :=
    (axisContinuation R a hR ha A hA hn r s hop _ (scalar hN han 0)).1
  have hw : AnalyticOnNhd ℝ W Set.univ := analytic_weight hN han hR ha hA hn hop
    (fun x => (hlim x).2.1)
  have hreg (x : StrongDual ℝ a) (hx : x ∈ regularAxis a A r s) :
      RegularWeight.RegularData R a (J x) (J' x) ∧ W x = RegularWeight.weight R a (J x) (J' x) := by
    have hh (S : Finset E) (hS : S ∈ parabolics R a) (z : H) :
        AnalyticAt ℝ (fun Λ => N S (x + Λ) z) (0 : StrongDual ℝ a) :=
      (han S hS z _ (Set.mem_univ _)).comp (analyticAt_const.add analyticAt_id)
    obtain ⟨h, _, he⟩ := pairedNormalization R a A hA r s N hN x hx (fun S hS =>
      ⟨forward_analytic (fun Λ => N S (x + Λ)) (hh S hS),
        inverse_analytic (fun Λ => N S (x + Λ)) (hh S hS)⟩)
    have : NeBot (𝓝[regular R a] 0) := mem_closure_iff_nhdsWithin_neBot.mp (dense_theta_domain hR ha 0)
    exact ⟨h, ((hlim x).2.2.1 hx).limUnder_eq.symm.trans he.symm⟩
  refine ⟨hd, fun x => (hlim x).2.1, hw, hreg, ?_, ?_⟩
  · intro U hU he
    exact Continuous.ext_on hd hU hw.continuous fun x hx => (he x hx).trans (hreg x hx).2.symm
  · intro B hB x hx
    exact ContinuedWeight.trace (hw x hx) (hB x hx)

end Langlands.Stabilization.Local.WeightedReal
