import Langlands.Covering.KazhdanPatterson.KPIntertwiningDivisorPairingAbstract
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwinerNonvanishingStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwinerFactorizationStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwiningLimit
import Langlands.Covering.KazhdanPatterson.KPExceptionalNormalizingLimit
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLimit
import Langlands.Covering.GenuineBorelFlatTorusLaw
import Langlands.Analysis.Meromorphic.ContinuationUniqueness
import Langlands.Analysis.Meromorphic.IdentityTheorem

/-!
# Nonvanishing of the normalized long intertwining operator from its factorization

Near an exceptional point `ω` of the cover built from the Hilbert symbol of Kazhdan and Patterson,
the long intertwining integral of a flat family `F` through a suitable section `f ∈ 𝓕₀(ω)`
satisfies, at a point `g` with Iwasawa diagonal `t` and in its range of absolute convergence,

`(∏_{α>0} Λ_α(1 + z_α)) · I_{w₀}(F ν)(g) = ‖t‖^{w₀ν} · (∏_{α>0} Λ_α(z_α)) · E(ν)`

with `E` holomorphic on a connected open set `Ω ∋ 0` and `E(0) ≠ 0`
(`KPExceptionalLongIntertwinerFactorizationStatement`). This module proves that
`KPExceptionalLongIntertwinerNonvanishingStatement` follows.

The continued integral `Iw` is the height-divided one: in the chamber,
`I_{w₀}(F ν)(g) = ‖t‖^{w₀ν} · Iw(ν) f g`. Cancelling the nonzero height factor
`‖t‖^{w₀ν}` (`borelHeightCharacter`) at chamber points gives
`(∏_{α>0} Λ_α(1 + z_α)) · Iw(ν) f g = (∏_{α>0} Λ_α(z_α)) · E(ν)` there. By uniqueness of
meromorphic continuation (`eq_of_hasLocalDenominators`) this identity holds at every point of `Ω`
where both sides are defined. Near `0`, `(∏_{α>0} Λ_α(z_α))⁻¹ Iw(ν) f g` therefore equals
`(∏_{α>0} Λ_α(1 + z_α))⁻¹ E(ν)`, which tends to `a⁻¹ E(0) ≠ 0`, where `a > 0` is the limit of the
normalizing product (`kpWeil_tendsto_normalizingProduct`). So the normalized long intertwining
operator `Ĩ` does not vanish at `f`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Analysis.Meromorphic

open Set Filter _root_.Topology Metric
open scoped Manifold

section LocalDenominators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Local denominators are inherited by smaller domains of holomorphy. -/
private theorem hasLocalDenominators_mono_domain {Φ : E → ℂ} {D D' Ω : Set E}
    (h : HasLocalDenominators Φ D Ω) (hD : D' ⊆ D) : HasLocalDenominators Φ D' Ω := by
  intro t ht
  obtain ⟨W, hWo, hWc, htW, g, k, hg, hne, hk, heq⟩ := h t ht
  exact ⟨W, hWo, hWc, htW, g, k, hg, hne, hk, fun x hx => heq x ⟨hD hx.1, hx.2⟩⟩

/-- The product of two functions with local denominators has local denominators. -/
private theorem hasLocalDenominators_mul {Φ Ψ : E → ℂ} {D Ω : Set E}
    (hΦ : HasLocalDenominators Φ D Ω) (hΨ : HasLocalDenominators Ψ D Ω) :
    HasLocalDenominators (fun x => Φ x * Ψ x) D Ω := by
  intro t ht
  obtain ⟨W₁, hW₁o, hW₁c, htW₁, g₁, h₁, hg₁, hg₁ne, hh₁, heq₁⟩ := hΦ t ht
  obtain ⟨W₂, hW₂o, hW₂c, htW₂, g₂, h₂, hg₂, hg₂ne, hh₂, heq₂⟩ := hΨ t ht
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hW₁o.inter hW₂o) t ⟨htW₁, htW₂⟩
  have hB₁ : ball t δ ⊆ W₁ := fun x hx => (hball hx).1
  have hB₂ : ball t δ ⊆ W₂ := fun x hx => (hball hx).2
  obtain ⟨y, hyB, hy⟩ := exists_mul_ne_zero_of_isOpen_subset hg₁ hW₁o hW₁c hg₁ne hg₂ hW₂o hW₂c
    hg₂ne isOpen_ball hB₁ hB₂ ⟨t, mem_ball_self hδ⟩
  refine ⟨ball t δ, isOpen_ball, (convex_ball t δ).isPreconnected, mem_ball_self hδ,
    fun x => g₁ x * g₂ x, fun x => h₁ x * h₂ x, (hg₁.mono hB₁).mul (hg₂.mono hB₂), ⟨y, hyB, hy⟩,
    (hh₁.mono hB₁).mul (hh₂.mono hB₂), fun x hx => ?_⟩
  show g₁ x * g₂ x * (Φ x * Ψ x) = h₁ x * h₂ x
  rw [← heq₁ x ⟨hx.1, hB₁ hx.2⟩, ← heq₂ x ⟨hx.1, hB₂ hx.2⟩]
  ring

/-- A finite product of functions with local denominators has local denominators. -/
private theorem hasLocalDenominators_finsetProd {ι : Type*} (S : Finset ι) {Φ : ι → E → ℂ}
    {D Ω : Set E} (h : ∀ i ∈ S, HasLocalDenominators (Φ i) D Ω) :
    HasLocalDenominators (fun x => ∏ i ∈ S, Φ i x) D Ω := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro t _
    exact ⟨univ, isOpen_univ, isPreconnected_univ, mem_univ t, fun _ => 1, fun _ => 1,
      differentiableOn_const 1, ⟨t, mem_univ t, one_ne_zero⟩, differentiableOn_const 1,
      fun x _ => by simp⟩
  | insert a S ha ih =>
    simp only [Finset.prod_insert ha]
    exact hasLocalDenominators_mul (h a (Finset.mem_insert_self a S))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A function complex differentiable on an open set has local denominators at its points. -/
private theorem hasLocalDenominators_of_differentiableOn {Φ : E → ℂ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hΦ : DifferentiableOn ℂ Φ Ω) : HasLocalDenominators Φ Ω Ω := by
  intro t ht
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ t ht
  exact ⟨ball t δ, isOpen_ball, (convex_ball t δ).isPreconnected, mem_ball_self hδ,
    fun _ => 1, Φ, differentiableOn_const 1, ⟨t, mem_ball_self hδ, one_ne_zero⟩, hΦ.mono hball,
    fun x _ => one_mul (Φ x)⟩

/-- A meromorphic function has local denominators at every point, with its domain of
holomorphy. -/
private theorem hasLocalDenominators_of_isMeromorphicOn {Φ : E → ℂ} {U Ω : Set E}
    (h : IsMeromorphicOn 𝓘(ℂ, E) Φ U) : HasLocalDenominators Φ U Ω := by
  intro t _
  obtain ⟨-, -, -, hloc⟩ := isMeromorphicOn_iff.1 h
  obtain ⟨W, hWo, hWc, htW, g, k, hg, hne, hk, heq⟩ := hloc t
  exact ⟨W, hWo, hWc.isPreconnected, htW, g, k, hg, hne, hk, heq⟩

end LocalDenominators

/-- For `Λ` meromorphic on `ℂ`, `i ≠ j` and `n ≠ 0`, the function `ν ↦ Λ (a + n(νᵢ - νⱼ))` has
local denominators at every point, with domain the points `ν` at which `Λ` is analytic at
`a + n(νᵢ - νⱼ)`. -/
private theorem hasLocalDenominators_comp_affine {r : ℕ} {Λ : ℂ → ℂ}
    (hΛ : MeromorphicOn Λ univ) (a : ℂ) {n : ℕ} (hn : n ≠ 0) {i j : Fin r} (hij : i ≠ j)
    (Ω : Set (Fin r → ℂ)) :
    HasLocalDenominators (fun ν : Fin r → ℂ => Λ (a + n * (ν i - ν j)))
      {ν | AnalyticAt ℂ Λ (a + n * (ν i - ν j))} Ω := by
  intro t _
  have hzd : Differentiable ℂ (fun ν : Fin r → ℂ => a + (n : ℂ) * (ν i - ν j)) := by fun_prop
  obtain ⟨m, hm⟩ := hΛ (a + n * (t i - t j)) (mem_univ _)
  obtain ⟨ρ, hρ, hρan⟩ := Metric.eventually_nhds_iff.mp hm.eventually_analyticAt
  obtain ⟨δ, hδ, hδz⟩ := Metric.continuous_iff.mp hzd.continuous t ρ hρ
  refine ⟨ball t δ, isOpen_ball, (convex_ball t δ).isPreconnected, mem_ball_self hδ,
    fun ν => (a + n * (ν i - ν j) - (a + n * (t i - t j))) ^ m,
    fun ν => (a + n * (ν i - ν j) - (a + n * (t i - t j))) ^ m • Λ (a + n * (ν i - ν j)),
    ((hzd.sub_const _).pow m).differentiableOn, ?_, ?_, fun x _ => (smul_eq_mul _ _).symm⟩
  · set c : ℂ := ((δ / 2 : ℝ) : ℂ) with hc
    have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    refine ⟨t + Pi.single i c, ?_, ?_⟩
    · rw [mem_ball, dist_self_add_left, Pi.norm_single, hc, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      linarith
    · have hj : (Pi.single i c : Fin r → ℂ) j = 0 := by simp [hij.symm]
      have hdiff : a + n * ((t + Pi.single i c : Fin r → ℂ) i - (t + Pi.single i c : Fin r → ℂ) j) -
          (a + n * (t i - t j)) = n * c := by
        simp only [Pi.add_apply, Pi.single_eq_same, hj]
        ring
      dsimp only
      rw [hdiff]
      exact pow_ne_zero m (mul_ne_zero (Nat.cast_ne_zero.mpr hn) hc0)
  · intro ν hν
    exact ((hρan (hδz ν hν)).differentiableAt.comp ν (hzd ν)).differentiableWithinAt

end Langlands.Analysis.Meromorphic

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u

section WeilHilbert

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K,
    J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
    (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) =
      (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)

local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

variable [∀ v, TopologicalSpace ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite,
    IsOpen ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
      Set ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph
    (projection ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v)))
  (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
  (σ : RationalGL K r →* (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) (σ γ) =
    AdelicGL.rational K r γ)
  (ε : rootsOfUnity n K →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K)))

include hcoeff in
/-- On the cover built from the Hilbert symbol of Kazhdan and Patterson, the factorization of the
long intertwining integral near the exceptional points
(`KPExceptionalLongIntertwinerFactorizationProperties`) implies the nonvanishing of the normalized
long intertwining operator (`KPExceptionalLongIntertwinerNonvanishingProperties`). -/
theorem kpWeil_longIntertwinerNonvanishing_of_factorization
    (hFac : KPExceptionalLongIntertwinerFactorizationProperties D₀ c hOpen hπ hA σ hσ ε μ) :
    KPExceptionalLongIntertwinerNonvanishingProperties D₀ c hOpen hπ hA σ hσ ε μ := by
  intro ω l hEis hl hω χ hχ Λ hΛ Iw U hIw hmer Ĩ hĨ
  obtain ⟨f, hf, F, hF, g, t, ht, Ω, E, hΩo, hΩc, h0Ω, ⟨ν₀, hν₀Ω, hν₀⟩, hE, hE0, hfac⟩ :=
    hFac ω l hEis hl hω χ hχ Λ hΛ
  set Pos := Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2) with hPos
  have hmemPos : ∀ p ∈ Pos, p.1 < p.2 := fun p hp => (Finset.mem_filter.mp hp).2
  have hn : n ≠ 0 := NeZero.ne n
  have hmerΛ : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ :=
    fun i j hij => (hΛ i j hij).1
  obtain ⟨hUo, hUd, hIwd, -⟩ := isMeromorphicOn_iff.1 (hmer f hf g)
  -- The points at which the completed L-functions are analytic.
  set G₀ := {ν : Fin r → ℂ | ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}
    with hG₀
  set G₁ := {ν : Fin r → ℂ | ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (1 + n * (ν i - ν j))}
    with hG₁
  have hG₀o : IsOpen G₀ := by
    have h := isOpen_setOf_forall_analyticAt_affine n 0 Λ
    simp only [zero_add] at h
    exact h
  have hG₀d : Dense G₀ := by
    have h := dense_setOf_forall_analyticAt_affine n 0 hmerΛ
    simp only [zero_add] at h
    exact h
  have hG₁o : IsOpen G₁ := isOpen_setOf_forall_analyticAt_affine n 1 Λ
  have hG₁d : Dense G₁ := dense_setOf_forall_analyticAt_affine n 1 hmerΛ
  -- Step 1: continuation of the factorization identity to `Ω`.
  set Φ₁ : (Fin r → ℂ) → ℂ := fun ν =>
    (∏ p ∈ Pos, Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) * Iw ν f g with hΦ₁
  set Φ₂ : (Fin r → ℂ) → ℂ := fun ν =>
    (∏ p ∈ Pos, Λ p.1 p.2 (n * (ν p.1 - ν p.2))) * E ν with hΦ₂
  have hcont₁ : ContinuousOn Φ₁ (U ∩ G₁) := by
    intro ν hν
    refine ContinuousAt.continuousWithinAt ?_
    exact (DivisorPairing.continuousAt_prod_comp Pos Λ (fun p ν => 1 + (n : ℂ) * (ν p.1 - ν p.2))
      (fun p => by fun_prop) fun p hp => hν.2 _ _ (hmemPos p hp)).mul
      (hIwd.continuousOn.continuousAt (hUo.mem_nhds hν.1))
  have hcont₂ : ContinuousOn Φ₂ (Ω ∩ G₀) := by
    intro ν hν
    refine ContinuousAt.continuousWithinAt ?_
    exact (DivisorPairing.continuousAt_prod_comp Pos Λ (fun p ν => (n : ℂ) * (ν p.1 - ν p.2))
      (fun p => by fun_prop) fun p hp => hν.2 _ _ (hmemPos p hp)).mul
      (hE.continuousOn.continuousAt (hΩo.mem_nhds hν.1))
  have hloc₁ : HasLocalDenominators Φ₁ (U ∩ G₁) Ω := by
    refine hasLocalDenominators_mul (hasLocalDenominators_finsetProd Pos fun p hp => ?_)
      (hasLocalDenominators_mono_domain (hasLocalDenominators_of_isMeromorphicOn (hmer f hf g))
        Set.inter_subset_left)
    exact hasLocalDenominators_mono_domain
      (hasLocalDenominators_comp_affine (hmerΛ _ _ (hmemPos p hp)) 1 hn
        (hmemPos p hp).ne Ω) fun ν hν => hν.2 _ _ (hmemPos p hp)
  have hloc₂ : HasLocalDenominators Φ₂ (Ω ∩ G₀) Ω := by
    refine hasLocalDenominators_mul (hasLocalDenominators_finsetProd Pos fun p hp => ?_)
      (hasLocalDenominators_mono_domain (hasLocalDenominators_of_differentiableOn hΩo hE)
        Set.inter_subset_left)
    have h := hasLocalDenominators_comp_affine (hmerΛ _ _ (hmemPos p hp)) 0 hn
      (hmemPos p hp).ne Ω
    simp only [zero_add] at h
    exact hasLocalDenominators_mono_domain h fun ν hν => hν.2 _ _ (hmemPos p hp)
  have hagree : ∀ᶠ x in 𝓝 ν₀, x ∈ U ∩ G₁ → x ∈ Ω ∩ G₀ → Φ₁ x = Φ₂ x := by
    filter_upwards [(isOpen_setOf_isKPEisensteinDominant l).mem_nhds hν₀] with x hx hx₁ hx₂
    have h1 := hfac x hx₂.1 hx fun p hp => ⟨hx₂.2 _ _ (hmemPos p hp), hx₁.2 _ _ (hmemPos p hp)⟩
    have h2 := hIw x hx f hf F hF g t ht
    rw [h2] at h1
    apply mul_left_cancel₀ (borelHeightCharacter_ne_zero (fun i => x (Fin.rev i)) t)
    simp only [hΦ₁, hΦ₂]
    linear_combination h1
  have hid : ∀ x ∈ Ω, x ∈ U ∩ G₁ → x ∈ Ω ∩ G₀ → Φ₁ x = Φ₂ x :=
    eq_of_hasLocalDenominators hΩo hΩc (hUo.inter hG₁o) (hΩo.inter hG₀o)
      (fun x _ => hUd.inter_of_isOpen_left hG₁d hUo x) (hG₀d.open_subset_closure_inter hΩo)
      hcont₁ hcont₂ hloc₁ hloc₂ hν₀Ω hagree
  -- Step 2: the limit at `0`.
  obtain ⟨a, ha, hlimA⟩ :=
    kpWeil_tendsto_normalizingProduct hζ c hc ρ hJ s hs hcoeff ω hω χ hχ Λ hΛ
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  set Dom := {ν : Fin r → ℂ | ν ∈ U ∧ ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}
    with hDom
  have hDomo : IsOpen Dom := hUo.inter hG₀o
  have hDomd : Dense Dom := hUd.inter_of_isOpen_left hG₀d hUo
  have hlimA' := hlimA.mono_left (nhdsWithin_mono (0 : Fin r → ℂ)
    (Set.inter_subset_right : Dom ∩ G₁ ⊆ G₁))
  have hB : ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ), ∀ p ∈ Pos,
      AnalyticAt ℂ (Λ p.1 p.2) (n * (ν p.1 - ν p.2)) → Λ p.1 p.2 (n * (ν p.1 - ν p.2)) ≠ 0 := by
    refine (eventually_all_finset Pos).mpr fun p hp => ?_
    have hp' := hmemPos p hp
    obtain ⟨g₀, hg₀, hg₀Λ⟩ :=
      hω.exists_analyticAt_inv_completedLFunction hl hp' (hχ _ _ hp') (hΛ _ _ hp')
    have hz : Tendsto (fun ν : Fin r → ℂ => (n : ℂ) * (ν p.1 - ν p.2)) (𝓝 0) (𝓝 0) := by
      have hzc : Continuous (fun ν : Fin r → ℂ => (n : ℂ) * (ν p.1 - ν p.2)) := by fun_prop
      simpa using hzc.tendsto 0
    exact hz.eventually (eventually_ne_zero_of_eq_inv ((hmerΛ _ _ hp') 0 (Set.mem_univ 0))
      ((hΛ _ _ hp').not_eventually_eq_zero 0) hg₀.continuousAt hg₀Λ)
  have hlim : Tendsto (fun ν : Fin r → ℂ =>
      (∏ p ∈ Pos, Λ p.1 p.2 (n * (ν p.1 - ν p.2)))⁻¹ * Iw ν f g)
      (𝓝[Dom ∩ G₁] 0) (𝓝 ((a : ℂ)⁻¹ * E 0)) := by
    have hEc : Tendsto E (𝓝[Dom ∩ G₁] 0) (𝓝 (E 0)) :=
      (hE.continuousOn.continuousAt (hΩo.mem_nhds h0Ω)).tendsto.mono_left nhdsWithin_le_nhds
    refine ((hlimA'.inv₀ ha0).mul hEc).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hΩo.mem_nhds h0Ω),
      nhdsWithin_le_nhds hB, hlimA'.eventually_ne ha0] with ν hν hνΩ hνB hνA
    have hBne : ∏ p ∈ Pos, Λ p.1 p.2 (n * (ν p.1 - ν p.2)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => hνB p hp (hν.1.2 _ _ (hmemPos p hp))
    have h := hid ν hνΩ ⟨hν.1.1, hν.2⟩ ⟨hνΩ, hν.1.2⟩
    simp only [hΦ₁, hΦ₂] at h
    calc (∏ p ∈ Pos, Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2)))⁻¹ * E ν
        = (∏ p ∈ Pos, Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2)))⁻¹ *
            ((∏ p ∈ Pos, Λ p.1 p.2 (n * (ν p.1 - ν p.2)))⁻¹ *
              ((∏ p ∈ Pos, Λ p.1 p.2 (n * (ν p.1 - ν p.2))) * E ν)) := by
          rw [inv_mul_cancel_left₀ hBne]
      _ = (∏ p ∈ Pos, Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2)))⁻¹ *
            ((∏ p ∈ Pos, Λ p.1 p.2 (n * (ν p.1 - ν p.2)))⁻¹ *
              ((∏ p ∈ Pos, Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) * Iw ν f g)) := by
          rw [h]
      _ = (∏ p ∈ Pos, Λ p.1 p.2 (n * (ν p.1 - ν p.2)))⁻¹ * Iw ν f g := by
          rw [mul_left_comm _ (∏ p ∈ Pos, Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))),
            inv_mul_cancel_left₀ hνA]
  -- Step 3: identification of the limit.
  have : (𝓝[Dom ∩ G₁] (0 : Fin r → ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (hDomd.inter_of_isOpen_left hG₁d hDomo 0)
  have hĨg : Ĩ f g = (a : ℂ)⁻¹ * E 0 :=
    tendsto_nhds_unique ((hĨ f hf g).mono_left (nhdsWithin_mono _ Set.inter_subset_left)) hlim
  refine ⟨f, hf, fun hĨf => ?_⟩
  have h0 : Ĩ f g = 0 := by rw [hĨf]; rfl
  rw [hĨg] at h0
  exact mul_ne_zero (inv_ne_zero ha0) hE0 h0

end WeilHilbert

/-- `KPExceptionalLongIntertwinerNonvanishingStatement` follows from the factorization of the long
intertwining integral near the exceptional points
(`KPExceptionalLongIntertwinerFactorizationStatement`). -/
def KPExceptionalLongIntertwinerNonvanishingReduction : Prop :=
  KPExceptionalLongIntertwinerFactorizationStatement.{u} →
    KPExceptionalLongIntertwinerNonvanishingStatement.{u}

theorem kpExceptionalLongIntertwinerNonvanishingReduction :
    KPExceptionalLongIntertwinerNonvanishingReduction.{u} := by
  intro hFac K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε μ hε hμ
  exact kpWeil_longIntertwinerNonvanishing_of_factorization hζ c hc ρ hJ s hs hcoeff hOpen hπ _ _ _
    ε μ (hFac K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε μ hε hμ)

end Langlands.KazhdanPatterson
