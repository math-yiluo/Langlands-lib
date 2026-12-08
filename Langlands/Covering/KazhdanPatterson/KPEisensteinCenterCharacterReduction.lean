import Langlands.Covering.KazhdanPatterson.KPEisensteinLocalRegularizationReduction
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatCenterCharacter

/-!
# The infinitesimal character of the continued Kazhdan–Patterson Eisenstein series

This module proves `KPEisensteinCenterCharacterStatement` from
`KPCoverFrechetContinuationStatement` (near every point the continued series is a meromorphic
function with values in one Fréchet space of functions of uniform moderate growth) and
`CoverUniformGrowthTaylorStatement` (Taylor coefficients of weakly holomorphic curves in those
Fréchet spaces lie in the space).

For a central element `z`, the entire function `χ` is the one by which `z` acts on the flat
sections `f_ν` (`exists_differentiable_kpEisensteinSeries_centerInclusion`); where
`λ + Re ν − ρ` lies in the open dominant chamber (`IsKPEisensteinDominant`: consecutive
differences of `λ + Re ν` exceed `1`), `z` acts on the absolutely convergent series by the same
`χ ν`. The identity
`z · Eis ν f = χ ν Eis ν f` is propagated from the chamber to all of `U` by an open–closed
argument on `ℂʳ`. Near a point `ν₁`, a holomorphic numerator `k = q • F'` of the Fréchet
representative gives the holomorphic functions `ν ↦ ⟨z · k ν, g⟩ - χ ν k ν g`; if the identity
holds near some point of a connected neighbourhood `W` of `ν₁`, these vanish identically on `W`
by the identity theorem. At a point `ν ∈ W ∩ U` the series is recovered from the Taylor
coefficient of `k` of order `m` along a complex line through `ν` on which `q` vanishes to order
exactly `m`: that coefficient is `q⁽ᵐ⁾ Eis ν f`, an element of the Fréchet space, and `z` acts on
it by `χ ν` by the Leibniz rule.
-/

noncomputable section

universe u v w

open Filter Set Topology Metric
open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear NumberField
open Langlands.Analysis.Meromorphic Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)
open scoped Manifold CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction

/-- A holomorphic function that does not vanish identically near `ν₀` has a complex line through
`ν₀` along which it does not vanish identically near `ν₀`. -/
theorem exists_direction_not_eventually_eq_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {q : V → ℂ} {W : Set V} (hW : IsOpen W) (hq : DifferentiableOn ℂ q W)
    {ν₀ : V} (hν₀ : ν₀ ∈ W) (hqne : ∃ᶠ ν in 𝓝 ν₀, q ν ≠ 0) :
    ∃ e : V, ¬ ∀ᶠ t in 𝓝 (0 : ℂ), q (ν₀ + t • e) = 0 := by
  obtain ⟨R, hR, hRW⟩ := Metric.isOpen_iff.mp hW ν₀ hν₀
  obtain ⟨ν₂, hqν₂, hν₂⟩ := (hqne.and_eventually (ball_mem_nhds ν₀ (half_pos hR))).exists
  refine ⟨ν₂ - ν₀, fun h => hqν₂ ?_⟩
  have hen : ‖ν₂ - ν₀‖ < R / 2 := by rw [← dist_eq_norm]; exact hν₂
  have hmem : ∀ t : ℂ, ‖t‖ < 2 → ν₀ + t • (ν₂ - ν₀) ∈ W := by
    intro t ht
    apply hRW
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    calc ‖t‖ * ‖ν₂ - ν₀‖ ≤ 2 * ‖ν₂ - ν₀‖ := mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)
      _ < R := by linarith
  have han : AnalyticOnNhd ℂ (fun t : ℂ => q (ν₀ + t • (ν₂ - ν₀))) (ball 0 2) := fun t ht =>
    LineJet.analyticAt_slice hW hq (hmem t (by simpa using ht))
  have hz := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) 2).isPreconnected (mem_ball_self two_pos) h
  simpa using hz (by simp : (1 : ℂ) ∈ ball (0 : ℂ) 2)

section Core

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* AdelicGL K r)
  {N d : ℕ} (hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom)
  (hcalc : AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth)
  (rho : GroupScheme.MatrixRepresentation (kpLinearScheme K r) (Fin N))
  (s₀ : AdelicGroupPoints.rationalSubgroup K (kpLinearScheme K r) →* E)
  (hN : 0 < N) (hrho : GroupScheme.IsClosedSubgroup rho)

section Local

variable (R : ℝ) (L : Subgroup E)

local notation "𝔉" => Covering.CentralCover.UniformGrowthFrechetSpace hsmooth hcalc rho
  (linearSchemeProjection p) s₀ hN hrho R L

local notation "toF" => Covering.CentralCover.UniformGrowthFrechetSpace.toFun hsmooth hcalc rho
  (linearSchemeProjection p) s₀ hN hrho R L

local notation "ev" => Covering.CentralCover.evalCLM hsmooth hcalc rho
  (linearSchemeProjection p) s₀ hN hrho R L

set_option maxHeartbeats 1600000 in
/-- **Local propagation of an eigen-identity.** Assume `CoverUniformGrowthTaylorStatement`. Let
`Φ ν` be a family of functions on a finite central covering `E`, meromorphic in `ν` with domain
of holomorphy `U`, given on an open neighbourhood `B` of `ν₁` by a meromorphic function `F'` with
values in the Fréchet space of right `L`-invariant functions of uniform moderate growth (`L` of
finite level). Let `a` be an element of the archimedean enveloping algebra and `χ` an entire
function. If every neighbourhood of `ν₁` contains a point near which `a · Φ ν = χ ν Φ ν` for
`ν ∈ U`, then `a · Φ ν = χ ν Φ ν` for all `ν ∈ U` near `ν₁`. -/
theorem eventually_envelopingDerivative_eq_of_frechet
    (hI3 : Covering.CentralCover.CoverUniformGrowthTaylorStatement.{u, v})
    (hp : IsOpenMap p) (hπ : IsCoveringMap (linearSchemeProjection p))
    (hfc : Covering.CentralCover.IsFiniteCentralCovering (linearSchemeProjection p))
    (hL : Covering.CentralCover.IsFiniteLevelSubgroup (linearSchemeProjection p) L)
    (Φ : (Fin r → ℂ) → E → ℂ) (U : Set (Fin r → ℂ))
    (hmer : ∀ g : E, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Φ ν g) U)
    (a : ArchimedeanGL.EnvelopingAlgebra K r) {χ : (Fin r → ℂ) → ℂ} (hχ : Differentiable ℂ χ)
    {B : TopologicalSpace.Opens (Fin r → ℂ)} {F' : B → 𝔉} {S : Set B}
    (hF' : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) F' S) (hF'eq : ∀ ν ∈ S, toF (F' ν) = Φ ν)
    {ν₁ : Fin r → ℂ} (hν₁ : ν₁ ∈ B)
    (hclose : ∀ V ∈ 𝓝 ν₁, ∃ ν₂ ∈ V, ∀ᶠ ν in 𝓝 ν₂, ν ∈ U →
      envelopingDerivative p a (Φ ν) = fun g => χ ν * Φ ν g) :
    ∀ᶠ ν in 𝓝 ν₁, ν ∈ U → envelopingDerivative p a (Φ ν) = fun g => χ ν * Φ ν g := by
  classical
  obtain ⟨q, hq0, W, hWo, hWc, hν₁W, hWB, hqW, k, hk, hqk⟩ :=
    exists_holomorphicNumerator_of_isMeromorphicOn hF' ⟨ν₁, hν₁⟩
  have hUo : IsOpen U := (isMeromorphicOn_iff.mp (hmer 1)).1
  have hUd : Dense U := (isMeromorphicOn_iff.mp (hmer 1)).2.1
  have hΦd : ∀ g, DifferentiableOn ℂ (fun ν => Φ ν g) U :=
    fun g => (isMeromorphicOn_iff.mp (hmer g)).2.2.1
  let G : (Fin r → ℂ) → E → ℂ := fun ν => toF (k ν)
  have hGev : ∀ ν g, G ν g = ev g (k ν) := fun ν g =>
    (Covering.CentralCover.evalCLM_apply hsmooth hcalc rho _ s₀ hN hrho R L g (k ν)).symm
  have hGd : ∀ g, DifferentiableOn ℂ (fun ν => G ν g) W :=
    fun g => (hk (ev g)).congr fun ν _ => hGev ν g
  -- The numerator relation on the domain of holomorphy.
  have hnum : ∀ g : E, ∀ ν ∈ W ∩ U, q ν * Φ ν g = G ν g := by
    have hS : W ∩ U ⊆ closure ((W ∩ U) ∩ Subtype.val '' S) := by
      have hDB : (B : Set (Fin r → ℂ)) ⊆ closure (Subtype.val '' S) := by
        intro x hx
        exact image_closure_subset_closure_image continuous_subtype_val
          ⟨⟨x, hx⟩, hF'.2.1 _, rfl⟩
      exact fun x hx => (hWo.inter hUo).inter_closure ⟨hx, hDB (hWB hx.1)⟩
    intro g ν hν
    have heqS : EqOn (fun x => q x * Φ x g) (fun x => G x g) ((W ∩ U) ∩ Subtype.val '' S) := by
      rintro _ ⟨⟨htW, -⟩, ⟨t, htS, rfl⟩⟩
      have h2 := congrArg (ev g) (hqk t htS htW)
      rw [map_smul, smul_eq_mul, Covering.CentralCover.evalCLM_apply,
        Covering.CentralCover.evalCLM_apply] at h2
      change q t * Φ t g = G t g
      rw [← hF'eq t htS]
      exact h2
    exact heqS.of_subset_closure
      (((hqW.mono inter_subset_left).mul ((hΦd g).mono inter_subset_right)).continuousOn)
      ((hGd g).continuousOn.mono inter_subset_left) (fun _ hx => hx.1) hS hν
  have hGeq : ∀ x ∈ W ∩ U, G x = q x • Φ x := fun x hx => funext fun g => (hnum g x hx).symm
  have hGsmooth : ∀ x, IsArchimedeanSmooth p (G x) := fun x =>
    isArchimedeanSmooth_toFun p hsmooth hcalc rho s₀ hN hrho R L (k x)
  -- The action of `a` followed by evaluation at `g`, as a continuous linear form.
  let Da : E → 𝔉 →L[ℂ] ℂ := fun g =>
    envelopingDerivativeCLM p hsmooth hcalc rho s₀ hN hrho R L hπ a g
  have hDa : ∀ g x, Da g x = envelopingDerivative p a (toF x) g := fun g x =>
    envelopingDerivativeCLM_apply p hsmooth hcalc rho s₀ hN hrho R L hp hπ a g x
  -- The eigen-identity for `Φ ν` gives the eigen-identity for the numerator.
  have hPG : ∀ ν ∈ W ∩ U, (envelopingDerivative p a (Φ ν) = fun g => χ ν * Φ ν g) →
      ∀ g, Da g (k ν) = χ ν * G ν g := by
    intro ν hν hP g
    rw [hDa]
    change envelopingDerivative p a (G ν) g = χ ν * G ν g
    by_cases hqν : q ν = 0
    · have hG0 : G ν = 0 := by rw [hGeq ν hν, hqν, zero_smul]
      rw [hG0, envelopingDerivative_zero hp]
      simp
    · have hΦs : IsArchimedeanSmooth p (Φ ν) := by
        have hΦG : Φ ν = (q ν)⁻¹ • G ν := by
          rw [hGeq ν hν, smul_smul, inv_mul_cancel₀ hqν, one_smul]
        rw [hΦG]
        exact (hGsmooth ν).smul _
      rw [hGeq ν hν, envelopingDerivative_smul hp _ _ hΦs, hP]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  -- The eigen-identity for the numerator holds on all of `W`.
  obtain ⟨ν₂, hν₂W, hν₂⟩ := hclose W (hWo.mem_nhds hν₁W)
  have hW0 : ∀ g, ∀ ν ∈ W, Da g (k ν) = χ ν * G ν g := by
    intro g
    have hd : DifferentiableOn ℂ (fun ν => Da g (k ν) - χ ν * G ν g) W :=
      (hk (Da g)).sub (hχ.differentiableOn.mul (hGd g))
    obtain ⟨V, hVsub, hVo, hν₂V⟩ := _root_.mem_nhds_iff.mp (Filter.inter_mem hν₂ (hWo.mem_nhds hν₂W))
    have hVU : V ⊆ closure (V ∩ U) := hUd.open_subset_closure_inter hVo
    have hzero : EqOn (fun ν => Da g (k ν) - χ ν * G ν g) 0 V := by
      have h1 : EqOn (fun ν => Da g (k ν) - χ ν * G ν g) 0 (V ∩ U) := by
        intro ν hν
        have hνW : ν ∈ W := (hVsub hν.1).2
        change Da g (k ν) - χ ν * G ν g = 0
        rw [sub_eq_zero]
        exact hPG ν ⟨hνW, hν.2⟩ ((hVsub hν.1).1 hν.2) g
      exact h1.of_subset_closure (hd.mono fun x hx => (hVsub hx).2).continuousOn
        continuousOn_const inter_subset_left hVU
    have hev : (fun ν => Da g (k ν) - χ ν * G ν g) =ᶠ[𝓝 ν₂] 0 :=
      Filter.eventuallyEq_of_mem (hVo.mem_nhds hν₂V) hzero
    intro ν hν
    exact sub_eq_zero.mp
      (eqOn_zero_of_isPreconnected_of_eventuallyEq_zero hd hWo hWc.isPreconnected hν₂W hev hν)
  -- At a point of `W ∩ U`, recover `Φ ν` from a Taylor coefficient of the numerator.
  filter_upwards [hWo.mem_nhds hν₁W] with ν hνW hνU
  have hqne : ∃ᶠ x in 𝓝 ν, q x ≠ 0 := by
    intro h0
    apply hq0
    have h0' : q =ᶠ[𝓝 ν] 0 := h0.mono fun x hx => not_not.mp hx
    exact Filter.eventuallyEq_of_mem (hWo.mem_nhds hν₁W)
      (eqOn_zero_of_isPreconnected_of_eventuallyEq_zero hqW hWo hWc.isPreconnected hνW h0')
  obtain ⟨e, he⟩ := exists_direction_not_eventually_eq_zero hWo hqW hνW hqne
  have hν0 : ν + (0 : ℂ) • e = ν := by rw [zero_smul, add_zero]
  have hqan : AnalyticAt ℂ (fun t : ℂ => q (ν + t • e)) 0 :=
    LineJet.analyticAt_slice hWo hqW (by rw [hν0]; exact hνW)
  obtain ⟨hlow, hm⟩ := LineJet.iteratedDeriv_eq_zero_of_lt_and_ne_zero hqan he
  set m := analyticOrderNatAt (fun t : ℂ => q (ν + t • e)) 0 with hmdef
  set cq := iteratedDeriv m (fun t : ℂ => q (ν + t • e)) 0 with hcqdef
  obtain ⟨x, hx⟩ :=
    exists_lineTaylorCoefficient p hsmooth hcalc rho s₀ hN hrho R L hI3 hfc hL hWo hk hνW e m
  have hlineWU : {t : ℂ | ν + t • e ∈ W ∩ U} ∈ 𝓝 (0 : ℂ) :=
    ((hWo.inter hUo).preimage (f := fun t : ℂ => ν + t • e) (by fun_prop)).mem_nhds
      (show ν + (0 : ℂ) • e ∈ W ∩ U by rw [hν0]; exact ⟨hνW, hνU⟩)
  have hΦan : ∀ g, AnalyticAt ℂ (fun t : ℂ => Φ (ν + t • e) g) 0 := fun g =>
    LineJet.analyticAt_slice hUo (hΦd g) (by rw [hν0]; exact hνU)
  have hχan : AnalyticAt ℂ (fun t : ℂ => χ (ν + t • e)) 0 :=
    LineJet.analyticAt_slice isOpen_univ hχ.differentiableOn (mem_univ _)
  -- The Taylor coefficient is a nonzero multiple of `Φ ν`.
  have hxΦ : toF x = cq • Φ ν := by
    funext g
    rw [← Covering.CentralCover.evalCLM_apply hsmooth hcalc rho _ s₀ hN hrho R L g x, hx]
    have hev : (fun t : ℂ => ev g (k (ν + t • e))) =ᶠ[𝓝 0]
        fun t => q (ν + t • e) * Φ (ν + t • e) g := by
      filter_upwards [hlineWU] with t ht
      rw [← hGev, hnum g _ ht]
    rw [hev.iteratedDeriv_eq, LineJet.iteratedDeriv_mul_eq_of_forall_lt hqan (hΦan g) hlow]
    simp only [Pi.smul_apply, smul_eq_mul, zero_smul, add_zero]
    rw [hcqdef]
  have hΦx : Φ ν = cq⁻¹ • toF x := by rw [hxΦ, smul_smul, inv_mul_cancel₀ hm, one_smul]
  funext g
  have hxsm := isArchimedeanSmooth_toFun p hsmooth hcalc rho s₀ hN hrho R L x
  conv_lhs => rw [hΦx, envelopingDerivative_smul hp _ _ hxsm]
  rw [Pi.smul_apply, smul_eq_mul, ← hDa, hx]
  have hev : (fun t : ℂ => Da g (k (ν + t • e))) =ᶠ[𝓝 0]
      fun t => q (ν + t • e) * (χ (ν + t • e) * Φ (ν + t • e) g) := by
    filter_upwards [hlineWU] with t ht
    rw [hW0 g _ ht.1, ← hnum g _ ht]
    ring
  rw [hev.iteratedDeriv_eq,
    LineJet.iteratedDeriv_mul_eq_of_forall_lt hqan
      (show AnalyticAt ℂ (fun t : ℂ => χ (ν + t • e) * Φ (ν + t • e) g) 0 from
        hχan.mul (hΦan g)) hlow]
  simp only [zero_smul, add_zero]
  rw [inv_mul_cancel_left₀ hm]

end Local

/-- **Propagation of an eigen-identity from an open set.** Assume
`CoverUniformGrowthTaylorStatement`. Let `Φ ν` be a family of functions on a finite central
covering `E`, meromorphic in `ν` with domain of holomorphy `U`, which near every point of `ℂʳ` is
given by a meromorphic function with values in a Fréchet space of functions of uniform moderate
growth (`IsKPFrechetMeromorphic`). If an element `a` of the archimedean enveloping algebra acts on
`Φ ν` by the value `χ ν` of an entire function for all `ν ∈ U` in a nonempty open set, then it
does so for all `ν ∈ U`. -/
theorem envelopingDerivative_eq_of_frechet
    (hI3 : Covering.CentralCover.CoverUniformGrowthTaylorStatement.{u, v})
    (hp : IsOpenMap p) (hπ : IsCoveringMap (linearSchemeProjection p))
    (hfc : Covering.CentralCover.IsFiniteCentralCovering (linearSchemeProjection p))
    (Φ : (Fin r → ℂ) → E → ℂ) (U : Set (Fin r → ℂ))
    (hmer : ∀ g : E, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Φ ν g) U)
    {P : (E → ℂ) → Prop}
    (hfr : IsKPFrechetMeromorphic rho hN hrho hsmooth hcalc (linearSchemeProjection p) s₀ Φ P)
    (a : ArchimedeanGL.EnvelopingAlgebra K r) {χ : (Fin r → ℂ) → ℂ} (hχ : Differentiable ℂ χ)
    {V : Set (Fin r → ℂ)} (hVo : IsOpen V) (hVne : V.Nonempty)
    (hV : ∀ ν ∈ V, ν ∈ U → envelopingDerivative p a (Φ ν) = fun g => χ ν * Φ ν g) :
    ∀ ν ∈ U, envelopingDerivative p a (Φ ν) = fun g => χ ν * Φ ν g := by
  let Ω : Set (Fin r → ℂ) := {ν₀ | ∀ᶠ ν in 𝓝 ν₀, ν ∈ U →
    envelopingDerivative p a (Φ ν) = fun g => χ ν * Φ ν g}
  have hΩo : IsOpen Ω := isOpen_setOfPred_eventually_nhds
  have hΩc : IsClosed Ω := by
    refine isClosed_of_closure_subset fun ν₁ hν₁ => ?_
    obtain ⟨B, hν₁B, R, L, hL, F', S, hF', hF'eq⟩ := hfr ν₁
    exact eventually_envelopingDerivative_eq_of_frechet p hsmooth hcalc rho s₀ hN hrho R L hI3
      hp hπ hfc hL Φ U hmer a hχ hF' (fun ν hν => (hF'eq ν hν).1) hν₁B fun W hW =>
        mem_closure_iff_nhds.mp hν₁ W hW
  have hΩne : Ω.Nonempty := by
    obtain ⟨ν₀, hν₀⟩ := hVne
    exact ⟨ν₀, Filter.eventually_of_mem (hVo.mem_nhds hν₀) hV⟩
  have huniv : Ω = univ := IsClopen.eq_univ ⟨hΩc, hΩo⟩ hΩne
  intro ν hν
  have hνΩ : ν ∈ Ω := huniv ▸ mem_univ ν
  exact hνΩ.self_of_nhds hν

end Core

/-- **The infinitesimal character from the Fréchet continuation.** The Fréchet form of the
meromorphic continuation (`KPCoverFrechetContinuationStatement`) and the Taylor coefficients of
weakly holomorphic curves in the spaces of uniform moderate growth
(`CoverUniformGrowthTaylorStatement`) imply `KPEisensteinCenterCharacterStatement`. -/
theorem kpEisensteinCenterCharacter_of_inputs
    (h₁ : KPCoverFrechetContinuationStatement.{u, w})
    (h₃ : Covering.CentralCover.CoverUniformGrowthTaylorStatement.{u, max u w}) :
    KPEisensteinCenterCharacterStatement.{u, w} := by
  intro K _ _ _ n _ r A _ _ D c _ _ hOpen hπ hA σ hσ ε ω l hchar hexp Eis U hDom hMer
  let := D.adelicTopology
  have : IsTopologicalGroup D.cocycle.Extension := D.adelic_isTopologicalGroup hOpen
  intro z
  obtain ⟨χ, hχ, -, hser⟩ :=
    exists_differentiable_kpEisensteinSeries_centerInclusion D c hOpen hπ hA σ hσ hchar hexp z
  refine ⟨χ, hχ, fun f hf => ?_⟩
  obtain ⟨N, rho, hN, hrho, -⟩ := exists_kpMatrixEmbedding K r
  have hsmooth := GroupScheme.GeneralLinear.smoothOfRelativeDimensionStatement (Fin r)
    (CommRingCat.of K)
  have hcalc := Automorphic.GroupSchemeFunctions.adelicDifferentialCommutator_of_smooth K
    (kpLinearScheme K r) hsmooth
  have hfr := h₁ K n r A D c hOpen hπ hA σ hσ ε ω l hchar hexp Eis U hDom hMer f hf rho hN hrho
    hsmooth hcalc
  refine envelopingDerivative_eq_of_frechet (kpNumberFieldAdelicProjection D) hsmooth hcalc rho
    (kpCoverRationalLift D σ) hN hrho h₃ (kpNumberFieldAdelicProjection_isOpenMap D hOpen hπ)
    (kpCoverProjection_isCoveringMap D hOpen hπ) (isFiniteCentralCovering_kpCoverProjection D hOpen hπ)
    (fun ν => Eis ν f) U (hMer f hf) hfr _ hχ (isOpen_setOf_isKPEisensteinDominant l)
    (nonempty_setOf_isKPEisensteinDominant l) ?_
  intro ν hν _
  rw [hDom ν hν f hf _ (isFlatBorelFamily_flatBorelFamily _ f), hser ν hν f hf]
  rfl

/-- **Reduction of the infinitesimal character.** The Fréchet form of the meromorphic
continuation (`KPCoverFrechetContinuationStatement`) and the Taylor coefficients of weakly
holomorphic curves in the spaces of uniform moderate growth on finite central coverings
(`CoverUniformGrowthTaylorStatement`, at the universe of the cover) together imply
`KPEisensteinCenterCharacterStatement`. -/
def KPEisensteinCenterCharacterReductionStatement : Prop :=
  KPCoverFrechetContinuationStatement.{u, w} →
    Covering.CentralCover.CoverUniformGrowthTaylorStatement.{u, max u w} →
      KPEisensteinCenterCharacterStatement.{u, w}

theorem kpEisensteinCenterCharacterReduction :
    KPEisensteinCenterCharacterReductionStatement.{u, w} :=
  fun h₁ h₃ => kpEisensteinCenterCharacter_of_inputs h₁ h₃

end Langlands.KazhdanPatterson
