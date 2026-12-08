import Langlands.Covering.KazhdanPatterson.KPCoverSmoothCocycleStatement
import Langlands.Covering.KazhdanPatterson.KPEisensteinGenericInjectivity
import Langlands.Covering.KazhdanPatterson.KPEisensteinSmallRank
import Langlands.Covering.KazhdanPatterson.KPEisensteinChamberGluing

/-!
# The intertwining cocycle for smooth Kazhdan–Patterson sections, from composition continuity

The cocycle relation `M(w'w, ν) = M(w', wν) M(w, ν)` of Bernstein–Lapid, Theorem 2.3 (5), for
all sections `𝓕₀(ω)` of the adelic Kazhdan–Patterson cover, follows from the meromorphic
continuation and functional equations (`KPCoverSmoothSectionsStatement`), the continued Borel
constant term (`KPCoverSmoothConstantTermStatement`) and the continuity of the composite
`ν ↦ M(w', wν) M(w, ν) f` at the points where both continued operators are holomorphic
(`KPCoverSmoothCompositionContinuityStatement`, stated here).
-/

noncomputable section

universe u v

open Filter Topology MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic Langlands.GroupScheme
open scoped Manifold

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson

open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

/-! ### Elementary facts on parameters and continuations -/

section Parameters

variable {r : ℕ}

/-- Two functions continuous at a point and equal on a dense set agree at the point. -/
theorem eq_of_continuousAt_of_eqOn_dense {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {f g : X → Y} {S : Set X} (hS : Dense S) (heq : Set.EqOn f g S) {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) : f x = g x := by
  have : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hS x)
  exact tendsto_nhds_unique
    ((hf.tendsto.mono_left nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall heq))
    (hg.tendsto.mono_left nhdsWithin_le_nhds)

theorem kpWeylParameter_mul (u w : Equiv.Perm (Fin r)) (ν : Fin r → ℂ) :
    kpWeylParameter (u * w) ν = kpWeylParameter u (kpWeylParameter w ν) := by
  funext i
  simp [kpWeylParameter, mul_inv_rev, Equiv.Perm.mul_apply]

/-- The Weyl action on `ℂʳ` as a homeomorphism. -/
def kpWeylParameterHomeomorph (w : Equiv.Perm (Fin r)) : (Fin r → ℂ) ≃ₜ (Fin r → ℂ) where
  toFun := kpWeylParameter w
  invFun := kpWeylParameter w⁻¹
  left_inv ν := by
    rw [← kpWeylParameter_mul]
    funext i
    simp [kpWeylParameter]
  right_inv ν := by
    rw [← kpWeylParameter_mul]
    funext i
    simp [kpWeylParameter]
  continuous_toFun := continuous_pi fun i => continuous_apply _
  continuous_invFun := continuous_pi fun i => continuous_apply _

/-- The preimage of an open dense set under the Weyl action is open and dense. -/
theorem kpWeylParameter_preimage_isOpen_dense (w : Equiv.Perm (Fin r)) {U : Set (Fin r → ℂ)}
    (hU : IsOpen U ∧ Dense U) :
    IsOpen (kpWeylParameter w ⁻¹' U) ∧ Dense (kpWeylParameter w ⁻¹' U) :=
  ⟨hU.1.preimage (kpWeylParameterHomeomorph w).continuous,
    hU.2.preimage (kpWeylParameterHomeomorph w).isOpenMap⟩

/-- The parameters `μ ∈ ℂʳ` for which the real parts of `a + μ` are pairwise distinct form an
open dense set: the complement of finitely many real affine hyperplanes. -/
theorem kpExponentRegular_isOpen_dense (a : Fin r → ℝ) :
    IsOpen {μ : Fin r → ℂ | Function.Injective (fun i => a i + (μ i).re)} ∧
      Dense {μ : Fin r → ℂ | Function.Injective (fun i => a i + (μ i).re)} := by
  classical
  let J := {ij : Fin r × Fin r // ij.1 ≠ ij.2}
  let ℓ (i j : Fin r) : (Fin r → ℂ) →L[ℝ] ℝ :=
    Complex.reCLM.comp (((ContinuousLinearMap.proj i : (Fin r → ℂ) →L[ℂ] ℂ) -
      ContinuousLinearMap.proj j).restrictScalars ℝ)
  let V (b : J) : Set (Fin r → ℂ) := ℓ b.val.1 b.val.2 ⁻¹' {a b.val.2 - a b.val.1}ᶜ
  have hV : {μ : Fin r → ℂ | Function.Injective (fun i => a i + (μ i).re)} = ⋂ b, V b := by
    ext μ
    change (∀ ⦃i j⦄, a i + (μ i).re = a j + (μ j).re → i = j) ↔ _
    rw [Set.mem_iInter]
    constructor
    · intro h b hb
      change (μ b.val.1 - μ b.val.2).re = a b.val.2 - a b.val.1 at hb
      rw [Complex.sub_re] at hb
      exact b.property (h (by linarith))
    · intro h i j hij
      by_contra hne
      apply h ⟨(i, j), hne⟩
      change (μ i - μ j).re = a j - a i
      rw [Complex.sub_re]
      linarith
  have hsurj (b : J) : Function.Surjective (ℓ b.val.1 b.val.2) := by
    obtain ⟨⟨i, j⟩, hij⟩ := b
    intro x
    refine ⟨(Pi.single i (x : ℂ) : Fin r → ℂ), ?_⟩
    change ((Pi.single i (x : ℂ) : Fin r → ℂ) i - (Pi.single i (x : ℂ) : Fin r → ℂ) j).re = x
    simp [Pi.single_eq_of_ne' hij]
  have ho (b : J) : IsOpen (V b) := isOpen_compl_singleton.preimage (ℓ _ _).continuous
  have hd (b : J) : Dense (V b) :=
    (IsOpenQuotientMap.mk (hsurj b) (ℓ _ _).continuous
      ((ℓ _ _).toLinearMap.isOpenMap_of_finiteDimensional (hsurj b))).dense_preimage_iff.mpr
        (dense_compl_singleton _)
  rw [hV]
  exact ⟨isOpen_iInter_of_finite ho, dense_iInter_of_isOpen ho hd⟩

/-- There are `R₀`-regular parameters for every `R₀`. -/
theorem exists_isKPRegularParameter (R₀ : ℝ) : ∃ ν : Fin r → ℂ, IsKPRegularParameter R₀ ν := by
  refine ⟨fun i => ((-((i : ℕ) : ℝ) * (|R₀| + 1) : ℝ) : ℂ), fun i j hij => ?_⟩
  simp only [Complex.ofReal_re]
  rw [hij]
  push_cast
  have h : -((i : ℕ) : ℝ) * (|R₀| + 1) - -(((i : ℕ) : ℝ) + 1) * (|R₀| + 1) = |R₀| + 1 := by ring
  linarith [le_abs_self R₀]

theorem IsKPRegularParameter.mono {R₀ R₁ : ℝ} {ν : Fin r → ℂ} (h : R₀ ≤ R₁)
    (hν : IsKPRegularParameter R₁ ν) : IsKPRegularParameter R₀ ν :=
  fun i j hij => lt_of_le_of_lt h (hν i j hij)

end Parameters

section Continuations

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type*} [Group E]

/-- A family meromorphic in `ν` for every `g` has an open dense domain. -/
theorem isOpen_dense_of_isMeromorphicOn {Φ : (Fin r → ℂ) → E → ℂ} {U : Set (Fin r → ℂ)}
    (h : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Φ ν g) U) : IsOpen U ∧ Dense U :=
  ⟨(isMeromorphicOn_iff.mp (h 1)).1, (isMeromorphicOn_iff.mp (h 1)).2.1⟩

/-- Two continuations of the same intertwining integral agree on the intersection of their
domains: they agree on the open set of sufficiently regular parameters, and the identity
theorem applies. -/
theorem IsKPIntertwiningContinuation.eq {p : E →* AdelicGL K r} {I : (E → ℂ) → E → ℂ}
    {w : Equiv.Perm (Fin r)} {f : E → ℂ} {M M' : (Fin r → ℂ) → E → ℂ}
    {U U' : Set (Fin r → ℂ)}
    (hM : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M ν g) U)
    (hM' : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M' ν g) U')
    (hc : IsKPIntertwiningContinuation p I w f M)
    (hc' : IsKPIntertwiningContinuation p I w f M') :
    ∀ ν ∈ U, ν ∈ U' → M ν = M' ν := by
  obtain ⟨R, hR⟩ := hc
  obtain ⟨R', hR'⟩ := hc'
  intro ν hν hν'
  funext g
  obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
  refine (hM g).eq_of_eqOn_isOpen (hM' g) (isOpen_setOf_isKPRegularParameter (max R R'))
    (exists_isKPRegularParameter (max R R')) ?_ ν hν hν'
  intro z hz _ _
  have h₁ := hR z (IsKPRegularParameter.mono (le_max_left R R') hz) (flatBorelFamily p f)
    (isFlatBorelFamily_flatBorelFamily p f) g t ht
  have h₂ := hR' z (IsKPRegularParameter.mono (le_max_right R R') hz) (flatBorelFamily p f)
    (isFlatBorelFamily_flatBorelFamily p f) g t ht
  exact mul_left_cancel₀ (borelHeightCharacter_ne_zero _ t) (h₁.symm.trans h₂)

end Continuations

/-! ### Detection of sections by the continued constant term -/

section Detection

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type v}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  (σ : RationalGL K r →* D.cocycle.Extension)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c
local notation "Ω" => (M →* ℂˣ)
local notation "W" => Equiv.Perm (Fin r)
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "F" => flatBorelFamily p
local notation "χ" => kpEisensteinWeylCharacter D c σ hσ
local notation "δ" => fun m : M => (borelHalfModulus p
  (Subtype.mk (Subtype.val m) (kpPowerCenterPreimage_le_borelPreimage D c (Subtype.property m))) : ℂ)

variable [CompactSpace (AdeleQuotient K)]

set_option backward.isDefEq.respectTransparency false in
/-- Two Weyl expansions of the same function into flat families of sections, at a parameter
`ν` with pairwise distinct twisted real exponents, have equal identity components: the terms
transform under the lifted power-center torus by distinct characters. -/
theorem kpWeylExpansion_one_eq_of_constantTerm {ω : Ω} {l : Fin r → ℝ}
    (hl : IsKPEisensteinExponent D c ω l) {ν : Fin r → ℂ}
    (hν : Function.Injective (fun i => l i + (ν i).re))
    {e e' : E → ℂ} {N N' : W → E → ℂ}
    (hN : ∀ w, N w ∈ S (χ w ω)) (hN' : ∀ w, N' w ∈ S (χ w ω))
    (hCT : ∀ g : E,
      letI := D.adelicTopology
      borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) e g =
        ∑ w : W, F (N w) (fun i => ν (w⁻¹ i)) g)
    (hCT' : ∀ g : E,
      letI := D.adelicTopology
      borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) e' g =
        ∑ w : W, F (N' w) (fun i => ν (w⁻¹ i)) g)
    (he : e = e') : N 1 = N' 1 := by
  classical
  let ψ (w : W) : M →* ℂ := (Units.coeHom ℂ).comp
    (kpEisensteinTwist D c (fun i => ν (w⁻¹ i)) (χ w ω))
  have hψ : Function.Injective ψ := by
    intro w w' heq
    apply kpEisensteinWeylTwists_injective D c σ hσ hl hν
    ext m
    exact congrArg (fun h : M →* ℂ => h m) heq
  let C (w : W) := F (N w) (fun i => ν (w⁻¹ i))
  let C' (w : W) := F (N' w) (fun i => ν (w⁻¹ i))
  have hcov (w : W) (m : M) (g : E) : C w (m * g) = ψ w m * δ m * C w g :=
    kpFlatBorelFamily_covariance D c σ hOpen hπ hA hσ (hN w) _ m g
  have hcov' (w : W) (m : M) (g : E) : C' w (m * g) = ψ w m * δ m * C' w g :=
    kpFlatBorelFamily_covariance D c σ hOpen hπ hA hσ (hN' w) _ m g
  funext g
  let a (w : W) := C w g - C' w g
  have hcomb : ∑ w, a w • (ψ w : M → ℂ) = 0 := by
    funext m
    have hsum : ∑ w, C w (m * g) = ∑ w, C' w (m * g) := by
      rw [← hCT, ← hCT', he]
    have hz := sub_eq_zero.mpr hsum
    rw [← Finset.sum_sub_distrib] at hz
    have hterm (w : W) : C w (m * g) - C' w (m * g) = δ m * (a w * ψ w m) := by
      rw [hcov w, hcov' w]
      dsimp only [a]
      ring
    simp only [hterm, ← Finset.mul_sum] at hz
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact (mul_eq_zero.mp hz).resolve_left (Units.ne_zero _)
  have hli := (linearIndependent_monoidHom M ℂ).comp ψ hψ
  have h := (Fintype.linearIndependent_iff.mp hli a hcomb) 1
  have hId : F (N 1) ν g = F (N' 1) ν g := sub_eq_zero.mp (by
    simpa only [a, C, C', inv_one, Equiv.Perm.one_apply] using h)
  obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
  rw [isFlatBorelFamily_flatBorelFamily p (N 1) _ _ _ ht,
    isFlatBorelFamily_flatBorelFamily p (N' 1) _ _ _ ht] at hId
  exact mul_left_cancel₀ (borelHeightCharacter_ne_zero _ t) hId

end Detection

namespace WeilHilbertSymbol

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)
  {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
    (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection r K))
  (ε : rootsOfUnity n K →* ℂˣ)
  [∀ v, TopologicalSpace
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite,
    IsOpen ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
      Set ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph
    (projection ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v)))
  (haar : @Measure (Adeles K) (borel (Adeles K)))

local notation "𝒟" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "𝒮" => kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
local notation "ℰ" => kpNumberFieldEisensteinSeries hζ c hc ρ hJ s hs hcoeff hTor
local notation "𝓕₀" => kpNumberFieldEisensteinSections hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ
local notation "𝒳" => IsKPNumberFieldEisensteinCharacter hζ c hc ρ hJ s hs hcoeff hTor ε
local notation "𝒫" => kpNumberFieldAdelicProjection 𝒟
local notation "ℐ" => fun (w : Equiv.Perm (Fin r)) =>
  @borelIntertwiningIntegral K _ _ r _ _ (𝒟).adelicTopology 𝒫 𝒮
    (kpNumberFieldUnipotentLiftFamily 𝒟 hOpen hπ 𝒮
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)) haar w

/-- For each smooth section `f ∈ 𝓕₀(ω)`, the composite `ν ↦ M(w', wν) M(w, ν) f` of the
continued intertwining operators is continuous at every point `ν₀` where `M(w, ·) f` is
holomorphic with values in `𝓕₀(ʷω)` and the continuation for `w'` on all sections of `ʷω` is
holomorphic at `wν₀`. This is the analytic input that extends the cocycle relation of
Bernstein–Lapid, Theorem 2.3 (5), from generic parameters (§8.6) to all parameters for the smooth
finite-level sections of Kazhdan–Patterson, §II.1. For the compact-finite sections of
Bernstein–Lapid, Theorem 2.3 (3), the composite is automatically meromorphic. -/
def KPCoverSmoothCompositionContinuity : Prop :=
  letI := (𝒟).adelicTopology
  ∀ (ω : kpPowerCenterPreimage 𝒟 c →* ℂˣ) (l : Fin r → ℝ),
    𝒳 ω → IsKPEisensteinExponent 𝒟 c ω l →
    ∀ (w : Equiv.Perm (Fin r)) (ω₁ : kpPowerCenterPreimage 𝒟 c →* ℂˣ),
      IsConjugateCharacter (𝒮 (GroupScheme.GeneralLinear.permGL K w)) ω ω₁ →
    ∀ w' : Equiv.Perm (Fin r),
    ∀ f ∈ 𝓕₀ ω,
    ∀ (M₁ : (Fin r → ℂ) → (𝒟).cocycle.Extension → ℂ) (D₁ : Set (Fin r → ℂ)),
      (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M₁ ν g) D₁) →
      (∀ ν ∈ D₁, M₁ ν ∈ 𝓕₀ ω₁) →
      IsKPIntertwiningContinuation 𝒫 (ℐ w) w f M₁ →
    ∀ (MQ : ((𝒟).cocycle.Extension → ℂ) → (Fin r → ℂ) → (𝒟).cocycle.Extension → ℂ)
      (DQ : Set (Fin r → ℂ)),
      (∀ h ∈ 𝓕₀ ω₁, ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => MQ h ν g) DQ) →
      (∀ h ∈ 𝓕₀ ω₁, IsKPIntertwiningContinuation 𝒫 (ℐ w') w' h (MQ h)) →
    ∀ ν₀ ∈ D₁, kpWeylParameter w ν₀ ∈ DQ → ∀ g : (𝒟).cocycle.Extension,
      ContinuousAt (fun ν => MQ (M₁ ν) (kpWeylParameter w ν) g) ν₀

/-- The cocycle relation for all smooth sections, from the continuation and functional
equations, the continued constant term and the continuity of composites. -/
theorem kpCoverSmoothIntertwiningCocycle_of_inputs
    (hEis : KPCoverSmoothEisensteinMeromorphicContinuation hζ c hc ρ hJ s hs hcoeff hTor ε hOpen hπ)
    (hInt : KPCoverSmoothIntertwiningMeromorphicContinuation hζ c hc ρ hJ s hs hcoeff hTor ε
      hOpen hπ haar)
    (hFE : KPCoverSmoothFunctionalEquation hζ c hc ρ hJ s hs hcoeff hTor ε hOpen hπ haar)
    (hCT : KPCoverSmoothConstantTerm hζ c hc ρ hJ s hs hcoeff hTor ε hOpen hπ haar)
    (hCont : KPCoverSmoothCompositionContinuity hζ c hc ρ hJ s hs hcoeff hTor ε hOpen hπ haar) :
    KPCoverSmoothIntertwiningCocycle hζ c hc ρ hJ s hs hcoeff hTor ε hOpen hπ haar := by
  let _ := (𝒟).adelicTopology
  let _ : CompactSpace (AdeleQuotient K) := Langlands.Global.compactSpace_adeleQuotient K
  have hσ := kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor
  intro ω l hω hl w ω₁ hω₁ w' f hf M₁ D₁ hM₁ hM₁S hM₁c M₂ D₂ hM₂ hM₂c MQ DQ hMQ hMQc ν₀ hν₀
    hwν₀
  have hconj (u : Equiv.Perm (Fin r)) (ω' : kpPowerCenterPreimage 𝒟 c →* ℂˣ) :
      IsConjugateCharacter (𝒮 (GroupScheme.GeneralLinear.permGL K u)) ω'
        (kpEisensteinWeylCharacter 𝒟 c 𝒮 hσ u ω') :=
    (isConjugateCharacter_iff_kpEisensteinWeylCharacter 𝒟 c 𝒮 hσ u ω' _).mpr rfl
  obtain rfl : ω₁ = kpEisensteinWeylCharacter 𝒟 c 𝒮 hσ w ω :=
    (isConjugateCharacter_iff_kpEisensteinWeylCharacter 𝒟 c 𝒮 hσ w ω ω₁).mp hω₁
  set ω₁ := kpEisensteinWeylCharacter 𝒟 c 𝒮 hσ w ω with hω₁_def
  set ω₂ := kpEisensteinWeylCharacter 𝒟 c 𝒮 hσ w' ω₁ with hω₂_def
  have hl₁ := IsKPEisensteinExponent.weyl 𝒟 c 𝒮 hσ hl w
  have hl₂ := IsKPEisensteinExponent.weyl 𝒟 c 𝒮 hσ hl₁ w'
  have hχ₁ : 𝒳 ω₁ := IsKPEisensteinCharacter.weyl 𝒟 c 𝒮 hσ hOpen hω w
  have hχ₂ : 𝒳 ω₂ := IsKPEisensteinCharacter.weyl 𝒟 c 𝒮 hσ hOpen hχ₁ w'
  have hc₀₂ : IsConjugateCharacter (𝒮 (GroupScheme.GeneralLinear.permGL K (w' * w))) ω ω₂ := by
    have h := hconj (w' * w) ω
    rwa [kpEisensteinWeylCharacter_mul] at h
  -- Eisenstein families for `ω`, `ω₁`, `ω₂`
  obtain ⟨E₀, U₀, hE₀⟩ := hEis ω l hω hl
  obtain ⟨E₁, U₁, hE₁⟩ := hEis ω₁ _ hχ₁ hl₁
  obtain ⟨E₂, U₂, hE₂⟩ := hEis ω₂ _ hχ₂ hl₂
  -- intertwining families with values in the section spaces
  obtain ⟨N₀, V₀, hN₀⟩ := hInt ω l hω hl (w' * w) ω₂ hc₀₂
  obtain ⟨N₁, V₁, hN₁⟩ := hInt ω₁ _ hχ₁ hl₁ w' ω₂ (hconj w' ω₁)
  choose N₂ V₂ hN₂ using fun u : Equiv.Perm (Fin r) =>
    hInt ω₂ _ hχ₂ hl₂ u (kpEisensteinWeylCharacter 𝒟 c 𝒮 hσ u ω₂) (hconj u ω₂)
  -- open dense domains
  have h0 : (0 : (𝒟).cocycle.Extension → ℂ) ∈ 𝓕₀ ω := Submodule.zero_mem _
  have h1 : (0 : (𝒟).cocycle.Extension → ℂ) ∈ 𝓕₀ ω₁ := Submodule.zero_mem _
  have h2 : (0 : (𝒟).cocycle.Extension → ℂ) ∈ 𝓕₀ ω₂ := Submodule.zero_mem _
  have dD₁ := isOpen_dense_of_isMeromorphicOn hM₁
  have dD₂ := isOpen_dense_of_isMeromorphicOn hM₂
  have dDQ := isOpen_dense_of_isMeromorphicOn (hMQ 0 h1)
  have dU₀ := isOpen_dense_of_isMeromorphicOn (hE₀ 0 h0).2.1
  have dU₁ := isOpen_dense_of_isMeromorphicOn (hE₁ 0 h1).2.1
  have dU₂ := isOpen_dense_of_isMeromorphicOn (hE₂ 0 h2).2.1
  have dV₀ := isOpen_dense_of_isMeromorphicOn (hN₀ 0 h0).1
  have dV₁ := isOpen_dense_of_isMeromorphicOn (hN₁ 0 h1).1
  have dV₂ (u : Equiv.Perm (Fin r)) := isOpen_dense_of_isMeromorphicOn (hN₂ u 0 h2).1
  -- the regular parameters for `ω₂`
  set l₂ : Fin r → ℝ := fun i => l (w⁻¹ (w'⁻¹ i)) with hl₂_def
  set R₂ : Set (Fin r → ℂ) := {μ | Function.Injective (fun i => l₂ i + (μ i).re)} with hR₂_def
  have dR₂ := kpExponentRegular_isOpen_dense l₂
  -- the good set
  set Q₂ : Set (Fin r → ℂ) := U₂ ∩ (⋂ u, V₂ u) ∩ R₂ with hQ₂_def
  have dQ₂ : IsOpen Q₂ ∧ Dense Q₂ := by
    have dV : IsOpen (⋂ u, V₂ u) ∧ Dense (⋂ u, V₂ u) :=
      ⟨isOpen_iInter_of_finite fun u => (dV₂ u).1,
        dense_iInter_of_isOpen (fun u => (dV₂ u).1) fun u => (dV₂ u).2⟩
    exact ⟨(dU₂.1.inter dV.1).inter dR₂.1,
      (dU₂.2.inter_of_isOpen_left dV.2 dU₂.1).inter_of_isOpen_left dR₂.2 (dU₂.1.inter dV.1)⟩
  set G : Set (Fin r → ℂ) := D₁ ∩ D₂ ∩ kpWeylParameter w ⁻¹' DQ ∩ U₀ ∩ V₀ ∩
    kpWeylParameter w ⁻¹' (U₁ ∩ V₁) ∩ kpWeylParameter (w' * w) ⁻¹' Q₂ with hG_def
  have dG : Dense G := by
    have i₁ := kpWeylParameter_preimage_isOpen_dense w dDQ
    have i₂ := kpWeylParameter_preimage_isOpen_dense w
      ⟨dU₁.1.inter dV₁.1, dU₁.2.inter_of_isOpen_left dV₁.2 dU₁.1⟩
    have i₃ := kpWeylParameter_preimage_isOpen_dense (w' * w) dQ₂
    have a₁ : IsOpen (D₁ ∩ D₂) ∧ Dense (D₁ ∩ D₂) :=
      ⟨dD₁.1.inter dD₂.1, dD₁.2.inter_of_isOpen_left dD₂.2 dD₁.1⟩
    have a₂ := And.intro (a₁.1.inter i₁.1) (a₁.2.inter_of_isOpen_left i₁.2 a₁.1)
    have a₃ := And.intro (a₂.1.inter dU₀.1) (a₂.2.inter_of_isOpen_left dU₀.2 a₂.1)
    have a₄ := And.intro (a₃.1.inter dV₀.1) (a₃.2.inter_of_isOpen_left dV₀.2 a₃.1)
    have a₅ := And.intro (a₄.1.inter i₂.1) (a₄.2.inter_of_isOpen_left i₂.2 a₄.1)
    exact a₅.2.inter_of_isOpen_left i₃.2 a₅.1
  -- the identity at the generic points
  have hgen : ∀ ν ∈ G, M₂ ν = MQ (M₁ ν) (kpWeylParameter w ν) := by
    rintro ν ⟨⟨⟨⟨⟨⟨hνD₁, hνD₂⟩, hνQ⟩, hνU₀⟩, hνV₀⟩, ⟨hμU₁, hμV₁⟩⟩, ⟨⟨hμ₂U₂, hμ₂V₂⟩, hμ₂R⟩⟩
    set μ := kpWeylParameter w ν with hμ_def
    set μ₂ := kpWeylParameter (w' * w) ν with hμ₂_def
    have hμ₂ : kpWeylParameter w' μ = μ₂ := (kpWeylParameter_mul w' w ν).symm
    rw [Set.mem_iInter] at hμ₂V₂
    have hM₁ν := hM₁S ν hνD₁
    -- functional equations
    have fe₁ : E₀ f ν = E₁ (M₁ ν) μ :=
      hFE ω l hω hl w ω₁ hω₁ f hf (E₀ f) U₀ (hE₀ f hf).2.1 (hE₀ f hf).1 M₁ D₁ hM₁ hM₁S hM₁c
        E₁ U₁ (fun h hh => (hE₁ h hh).2.1) (fun h hh => (hE₁ h hh).1) ν ⟨hνU₀, hνD₁⟩ hμU₁
    have fe₂ : E₀ f ν = E₂ (N₀ f ν) μ₂ :=
      hFE ω l hω hl (w' * w) ω₂ hc₀₂ f hf (E₀ f) U₀ (hE₀ f hf).2.1 (hE₀ f hf).1 (N₀ f) V₀
        (hN₀ f hf).1 (hN₀ f hf).2.1 (hN₀ f hf).2.2 E₂ U₂ (fun h hh => (hE₂ h hh).2.1)
        (fun h hh => (hE₂ h hh).1) ν ⟨hνU₀, hνV₀⟩ hμ₂U₂
    have fe₃ : E₁ (M₁ ν) μ = E₂ (N₁ (M₁ ν) μ) μ₂ := by
      rw [← hμ₂]
      exact hFE ω₁ _ hχ₁ hl₁ w' ω₂ (hconj w' ω₁) (M₁ ν) hM₁ν (E₁ (M₁ ν)) U₁ (hE₁ _ hM₁ν).2.1
        (hE₁ _ hM₁ν).1 (N₁ (M₁ ν)) V₁ (hN₁ _ hM₁ν).1 (hN₁ _ hM₁ν).2.1 (hN₁ _ hM₁ν).2.2 E₂ U₂
        (fun h hh => (hE₂ h hh).2.1) (fun h hh => (hE₂ h hh).1) μ ⟨hμU₁, hμV₁⟩ (hμ₂ ▸ hμ₂U₂)
    -- the two sections of `ω₂` with equal Eisenstein values at `μ₂`
    have hh₁ : N₀ f ν ∈ 𝓕₀ ω₂ := (hN₀ f hf).2.1 ν hνV₀
    have hh₂ : N₁ (M₁ ν) μ ∈ 𝓕₀ ω₂ := (hN₁ _ hM₁ν).2.1 μ hμV₁
    have hEeq : E₂ (N₀ f ν) μ₂ = E₂ (N₁ (M₁ ν) μ) μ₂ := fe₂.symm.trans (fe₁.trans fe₃)
    -- the identity term of the intertwining families of `ω₂`
    have hone : ∀ h ∈ 𝓕₀ ω₂, N₂ 1 h μ₂ = h := by
      intro h hh
      have hcont : IsKPIntertwiningContinuation 𝒫 (ℐ 1) 1 h (fun _ => h) := by
        refine ⟨0, fun z _ F hF g t ht => ?_⟩
        simp only
        rw [borelIntertwiningIntegral_one, hF z g t ht]
        congr 1
      exact IsKPIntertwiningContinuation.eq (hN₂ 1 h hh).1
        (fun g => isMeromorphicOn_const (h g)) (hN₂ 1 h hh).2.2 hcont μ₂ (hμ₂V₂ 1)
        (Set.mem_univ _)
    have hdet : N₂ 1 (N₀ f ν) μ₂ = N₂ 1 (N₁ (M₁ ν) μ) μ₂ := by
      refine kpWeylExpansion_one_eq_of_constantTerm 𝒟 c 𝒮 hOpen hπ
        (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ
        hl₂ hμ₂R (N := fun u => N₂ u (N₀ f ν) μ₂) (N' := fun u => N₂ u (N₁ (M₁ ν) μ) μ₂)
        (fun u => (hN₂ u _ hh₁).2.1 μ₂ (hμ₂V₂ u)) (fun u => (hN₂ u _ hh₂).2.1 μ₂ (hμ₂V₂ u))
        (fun g => ?_) (fun g => ?_) (congrArg (fun x => x) hEeq)
      · exact hCT ω₂ _ hχ₂ hl₂ _ hh₁ (E₂ _) U₂ (hE₂ _ hh₁).2.1 (hE₂ _ hh₁).1
          (fun u => N₂ u (N₀ f ν)) V₂ (fun u => (hN₂ u _ hh₁).1) (fun u => (hN₂ u _ hh₁).2.2)
          μ₂ hμ₂U₂ hμ₂V₂ g
      · exact hCT ω₂ _ hχ₂ hl₂ _ hh₂ (E₂ _) U₂ (hE₂ _ hh₂).2.1 (hE₂ _ hh₂).1
          (fun u => N₂ u (N₁ (M₁ ν) μ)) V₂ (fun u => (hN₂ u _ hh₂).1)
          (fun u => (hN₂ u _ hh₂).2.2) μ₂ hμ₂U₂ hμ₂V₂ g
    rw [hone _ hh₁, hone _ hh₂] at hdet
    -- comparison of the given continuations with the chosen families
    have u₂ : M₂ ν = N₀ f ν :=
      IsKPIntertwiningContinuation.eq hM₂ (hN₀ f hf).1 hM₂c (hN₀ f hf).2.2 ν hνD₂ hνV₀
    have uQ : MQ (M₁ ν) μ = N₁ (M₁ ν) μ :=
      IsKPIntertwiningContinuation.eq (hMQ _ hM₁ν) (hN₁ _ hM₁ν).1 (hMQc _ hM₁ν)
        (hN₁ _ hM₁ν).2.2 μ hνQ hμV₁
    rw [u₂, uQ, hdet]
  -- passage to the limit at `ν₀`
  funext g
  have hcont₂ : ContinuousAt (fun ν => M₂ ν g) ν₀ :=
    ((isMeromorphicOn_iff.mp (hM₂ g)).2.2.1.differentiableAt
      (dD₂.1.mem_nhds hν₀.2)).continuousAt
  have hcontQ := hCont ω l hω hl w ω₁ hω₁ w' f hf M₁ D₁ hM₁ hM₁S hM₁c MQ DQ hMQ hMQc ν₀ hν₀.1
    hwν₀ g
  exact eq_of_continuousAt_of_eqOn_dense dG (fun ν hν => congrFun (hgen ν hν) g) hcont₂ hcontQ

end WeilHilbertSymbol

/-- The continuity of composites of continued intertwining operators for all smooth sections of
the adelic Kazhdan–Patterson cover, for the data of `KPCoverSmoothSectionsStatement`. -/
def KPCoverSmoothCompositionContinuityStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r : ℕ) (c : ℤ)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection r K))
    [∀ v, TopologicalSpace
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    [∀ v, IsTopologicalGroup
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    (hOpen : ∀ᶠ v in cofinite,
      IsOpen ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
        Set ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
          v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph
      (projection ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v)))
    (ε : rootsOfUnity n K →* ℂˣ) (haar : @Measure (Adeles K) (borel (Adeles K))),
    Function.Injective ε → IsCovolumeOneAdeleHaar haar →
    WeilHilbertSymbol.KPCoverSmoothCompositionContinuity hζ c hc ρ hJ s hs hcoeff hTor ε hOpen hπ
      haar

/-- Bernstein–Lapid, Theorem 2.3 (5), for all smooth sections of the adelic Kazhdan–Patterson
cover, from Theorem 2.3 (1), (3), (4), (6) for these sections, the continued Borel constant
term and the continuity of composites of continued intertwining operators. -/
theorem kpCoverSmoothIntertwiningCocycleStatement_of_inputs
    (hS : KPCoverSmoothSectionsStatement.{u}) (hCT : KPCoverSmoothConstantTermStatement.{u})
    (hC : KPCoverSmoothCompositionContinuityStatement.{u}) :
    KPCoverSmoothIntertwiningCocycleStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε haar hε hhaar
  obtain ⟨hE, hM, hFE, -⟩ := hS K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε haar hε hhaar
  exact WeilHilbertSymbol.kpCoverSmoothIntertwiningCocycle_of_inputs hζ c hc ρ hJ s hs hcoeff
    hTor ε hOpen hπ haar hE hM hFE
    (hCT K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε haar hε hhaar)
    (hC K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε haar hε hhaar)

end Langlands.KazhdanPatterson
