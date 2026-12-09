import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningContinuationComparison
import Langlands.Covering.KazhdanPatterson.KPCoverSmoothCocycleReduction

/-!
# Transfer of the intertwining cocycle at regular parameters

Scalar linearity on the normalization strip and the cocycle of the completed root ratios
transfer an identity of meromorphic continuations to one of normalized flat values.
-/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Set Filter _root_.MeasureTheory
open Langlands.Analysis.Meromorphic Langlands.Global Langlands.GeneralLinear NumberField
open Langlands.Covering.GenuineAutomorphic NormalizedIntertwiningOperator
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type v}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}
  {hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))}
  {hA : ∀ a : A, a ^ n = 1} {σ : RationalGL K r →* D.cocycle.Extension}
  {hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ}
  {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
  {μ : @Measure (Adeles K) (borel (Adeles K))}
  {N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
  {χ : Fin r → Fin r → HeckeCharacter K} {Λ : Fin r → Fin r → ℂ → ℂ}

local notation "E" => D.cocycle.Extension
local notation "P" => kpNumberFieldAdelicProjection D
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "V" => (Fin r → ℂ)
private abbrev flatValueStrip (n : ℕ) {r : ℕ} (ex : Fin r → ℝ) : Set (Fin r → ℂ) :=
  {ν | ∀ i j : Fin r, i < j → (n : ℝ) * ((ex j + (ν j).re) - (ex i + (ν i).re)) < 1}

private theorem flatBorelFamily_smul_section {H : Type*} [Group H] (p : H →* AdelicGL K r)
    (k : ℂ) (f : H → ℂ) (ν : V) :
    flatBorelFamily p (k • f) ν = k • flatBorelFamily p f ν := by
  funext g
  simp only [flatBorelFamily, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- The normalized operator commutes with complex scalar multiplication at a flat value
in the strip. -/
theorem IsKPNormalizedIntertwiningFamily.smul_flatValue
    (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hχ : ∀ i j, i ≠ j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
    (hχinv : ∀ i j, i ≠ j → χ j i = (χ i j)⁻¹)
    (hΛ : ∀ i j, i ≠ j → (χ i j).IsCompletedLFunction (Λ i j))
    {f : E → ℂ} (hf : f ∈ S ω) {F : V → E → ℂ} (hF : IsFlatBorelFamily P f F)
    (w : Equiv.Perm (Fin r)) (k : ℂ) {ν : V} (hν : ν ∈ flatValueStrip n l) :
    N w (k • F ν) = k • N w (F ν) := by
  let := D.adelicTopology
  have hkf : k • f ∈ S ω := (S ω).smul_mem k hf
  let Fk := flatBorelFamily P (k • f)
  have hFk : IsFlatBorelFamily P (k • f) Fk := isFlatBorelFamily_flatBorelFamily _ _
  have htwist (s : V) : Fk s = k • F s := by
    rw [hF.eq_flatBorelFamily]
    exact flatBorelFamily_smul_section P k f s
  obtain ⟨x, hx, hxdom⟩ :=
    (dense_kpIntertwiningNormalizationRegular n hΛ).inter_nhds_nonempty
      (eventually_dominant (dominant_basePoint l))
  funext g
  change N w (k • F ν) g = k * N w (F ν) g
  rw [← htwist]
  refine eqOn_of_isPreconnected_of_eventuallyEq
    (hN.differentiableOn_flatValue hω hl hχ hχinv hΛ w hkf hFk g)
    ((hN.differentiableOn_flatValue hω hl hχ hχinv hΛ w hf hF g).const_mul k)
    (isOpen_strip n l) (convex_strip n l).isPreconnected (mem_strip_of_dominant n hxdom) ?_ hν
  filter_upwards [eventually_dominant hxdom, (isOpen_kpIntertwiningNormalizationRegular n Λ).mem_nhds hx]
    with s hsdom hsreg
  have hI : borelIntertwiningIntegral U μ w (Fk s) g =
      k * borelIntertwiningIntegral U μ w (F s) g := by
    rw [htwist]
    unfold borelIntertwiningIntegral
    exact integral_smul k (borelIntertwiningIntegrand U w (F s) g)
  rw [hN.eq_factor_mul_integral hω hl hχ hχinv hΛ w hkf hFk hsdom hsreg g,
    hN.eq_factor_mul_integral hω hl hχ hχinv hΛ w hf hF hsdom hsreg g, hI, mul_left_comm]

private theorem flatBorelFamily_eq_of_untwist {L : Type*} [Group L] {p : L →* AdelicGL K r}
    {G H : L → ℂ} {η : V}
    (h : flatBorelFamily p G (-η) = H) : flatBorelFamily p H η = G := by
  rw [← h]
  funext g
  exact (eq_borelHeightCharacter_mul_flatBorelFamily_neg G η
    (exists_isBorelIwasawaDiagonal (p g)).choose_spec).symm

/-- The normalized value for `b` lies in the flat family of a conjugate section,
and multiplication by `a` gives the normalized value for `a * b`. -/
def KPNormalizedFlatValueCocycleAt
    (N : Equiv.Perm (Fin r) → (E → ℂ) → E → ℂ) (a b : Equiv.Perm (Fin r))
    (ω₁ : kpPowerCenterPreimage D c →* ℂˣ) (G : E → ℂ) (ν : V) : Prop :=
  (∃ h ∈ S ω₁, flatBorelFamily P h (kpWeylParameter b ν) = N b G) ∧
    N (a * b) G = N a (N b G)

/-- At an ordered-root regular parameter in both strips, the normalized cocycle follows
from the cocycle of the meromorphic continuations at that parameter and section
membership of the inner continued value. -/
theorem IsKPNormalizedIntertwiningFamily.flatValueCocycleAt_of_continuations
    (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hχ : ∀ i j, i ≠ j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
    (hχinv : ∀ i j, i ≠ j → χ j i = (χ i j)⁻¹)
    (hΛ : ∀ i j, i ≠ j → (χ i j).IsCompletedLFunction (Λ i j))
    {f : E → ℂ} (hf : f ∈ S ω) {F : V → E → ℂ} (hF : IsFlatBorelFamily P f F)
    (a b : Equiv.Perm (Fin r)) {ω₁ : kpPowerCenterPreimage D c →* ℂˣ}
    (hω₁ : IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K b)) ω ω₁)
    {ν : V} (hν : ν ∈ flatValueStrip n l)
    (hην : kpWeylParameter b ν ∈ flatValueStrip n (fun i => l (b⁻¹ i)))
    (hreg : IsKPIntertwiningNormalizationRegular n Λ ν)
    {M₁ M₂ Q : V → E → ℂ} {T₁ T₂ TQ : Set V}
    (hM₁ : letI := D.adelicTopology
      IsKPIntertwiningContinuation P (borelIntertwiningIntegral U μ b) b f M₁)
    (hM₂ : letI := D.adelicTopology
      IsKPIntertwiningContinuation P (borelIntertwiningIntegral U μ (a * b)) (a * b) f M₂)
    (hQ : letI := D.adelicTopology
      IsKPIntertwiningContinuation P (borelIntertwiningIntegral U μ a) a (M₁ ν) Q)
    (hm₁ : ∀ g, IsMeromorphicOn 𝓘(ℂ, V) (fun s => M₁ s g) T₁)
    (hm₂ : ∀ g, IsMeromorphicOn 𝓘(ℂ, V) (fun s => M₂ s g) T₂)
    (hmQ : ∀ g, IsMeromorphicOn 𝓘(ℂ, V) (fun s => Q s g) TQ)
    (hν₁ : ν ∈ T₁) (hν₂ : ν ∈ T₂) (hηQ : kpWeylParameter b ν ∈ TQ)
    (hsection : M₁ ν ∈ S ω₁) (hcomp : M₂ ν = Q (kpWeylParameter b ν)) :
    KPNormalizedFlatValueCocycleAt (hOpen := hOpen) (hπ := hπ) (hA := hA) (hσ := hσ)
      N a b ω₁ (F ν) ν := by
  obtain rfl := (isConjugateCharacter_iff_kpEisensteinWeylCharacter D c σ hσ b ω ω₁).mp hω₁
  let η := kpWeylParameter b ν
  let χ₁ (i j : Fin r) := χ (b⁻¹ i) (b⁻¹ j)
  let Λ₁ (i j : Fin r) := Λ (b⁻¹ i) (b⁻¹ j)
  have hω' := IsKPEisensteinCharacter.weyl D c σ hσ hOpen hω b
  have hl' := IsKPEisensteinExponent.weyl D c σ hσ hl b
  have hχ' : ∀ i j, i ≠ j → IsKPRootPowerHeckeCharacter D c
      (kpEisensteinWeylCharacter D c σ hσ b ω) i j (χ₁ i j) :=
    fun _ _ hij => isKPRootPowerHeckeCharacter_weyl_pullback hσ hχ b hij
  have hinv' : ∀ i j, i ≠ j → χ₁ j i = (χ₁ i j)⁻¹ :=
    fun _ _ hij => hχinv _ _ ((b⁻¹).injective.ne hij)
  have hΛ' : ∀ i j, i ≠ j → (χ₁ i j).IsCompletedLFunction (Λ₁ i j) :=
    fun _ _ hij => hΛ _ _ ((b⁻¹).injective.ne hij)
  have hreg' : IsKPIntertwiningNormalizationRegular n Λ₁ η :=
    fun _ _ hij => hreg _ _ ((b⁻¹).injective.ne hij)
  let Rb := kpIntertwiningNormalizationFactor n Λ b ν
  let Ra := kpIntertwiningNormalizationFactor n Λ₁ a η
  let R := kpIntertwiningNormalizationFactor n Λ (a * b) ν
  have hR : R = Rb * Ra := kpIntertwiningNormalizationScalarCocycle n Λ a b ν hreg
  let F₁ := flatBorelFamily P (M₁ ν)
  have hF₁ : IsFlatBorelFamily P (M₁ ν) F₁ := isFlatBorelFamily_flatBorelFamily _ _
  have hb : flatBorelFamily P (Rb • M₁ ν) η = N b (F ν) := flatBorelFamily_eq_of_untwist
    (hN.flatValueContinuationComparison hω hl hχ hχinv hΛ hf hF b hM₁ hm₁ ν hν hν₁ hreg)
  have hab : flatBorelFamily P (R • M₂ ν) (kpWeylParameter (a * b) ν) = N (a * b) (F ν) :=
    flatBorelFamily_eq_of_untwist
      (hN.flatValueContinuationComparison hω hl hχ hχinv hΛ hf hF (a * b) hM₂ hm₂ ν hν hν₂ hreg)
  have ha : flatBorelFamily P (Ra • Q η) (kpWeylParameter a η) = N a (F₁ η) :=
    flatBorelFamily_eq_of_untwist
      (hN.flatValueContinuationComparison hω' hl' hχ' hinv' hΛ' hsection hF₁ a hQ hmQ η hην hηQ hreg')
  refine ⟨⟨Rb • M₁ ν, (S _).smul_mem _ hsection, hb⟩, ?_⟩
  have hscale : N a (N b (F ν)) = Rb • N a (F₁ η) := by
    rw [← hb, flatBorelFamily_smul_section]
    exact hN.smul_flatValue hω' hl' hχ' hinv' hΛ' hsection hF₁ a Rb hην
  rw [hscale, ← ha, ← hab, kpWeylParameter_mul]
  change flatBorelFamily P (R • M₂ ν) (kpWeylParameter a η) =
    Rb • flatBorelFamily P (Ra • Q η) (kpWeylParameter a η)
  rw [hR, hcomp, flatBorelFamily_smul_section, flatBorelFamily_smul_section, smul_smul]

end Langlands.KazhdanPatterson
