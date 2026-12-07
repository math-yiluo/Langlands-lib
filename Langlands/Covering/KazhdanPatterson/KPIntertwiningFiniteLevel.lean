import Langlands.Covering.KazhdanPatterson.KPIntertwiningInducedLaw
import Langlands.Covering.GenuineBorelCompactIntertwining
import Langlands.Covering.GenuineEnvelopingDerivatives

/-!
# Finite level of the Kazhdan–Patterson intertwining integrals

The functions of finite level (`HasFiniteLevel`) on a cover of `GL_r(𝔸_K)` form a complex subspace
`finiteLevelFunctions p`. Finite level passes from a function to the members of the flat family
through it and to its Borel intertwining integrals. On the Kazhdan–Patterson cover
it follows that the height-normalized intertwining integral `kpNormalizedIntertwining` of a flat
family through a section `f ∈ 𝓕₀(ω)` has finite level, and that it lies in `𝓕₀(ʷω)` as soon as it
is smooth in the archimedean directions.
-/
noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Langlands.Global Langlands.GeneralLinear NumberField
open Langlands.Global.PrimitiveAdelicHeight
open Langlands.Covering.GenuineAutomorphic
open scoped _root_.Topology

universe u v w

namespace Langlands.Covering.GenuineAutomorphic

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  [TopologicalSpace E] {p : E →* AdelicGL K r}

variable (p) in
/-- The functions of finite level on `E` (`HasFiniteLevel p`), as a complex subspace of `E → ℂ`:
those right invariant under every element of some neighbourhood of the identity whose image has
trivial archimedean component. -/
def finiteLevelFunctions : Submodule ℂ (E → ℂ) where
  carrier := {φ | HasFiniteLevel p φ}
  add_mem' := by
    intro φ ψ hφ hψ
    change HasFiniteLevel p φ at hφ
    change HasFiniteLevel p ψ at hψ
    show HasFiniteLevel p (φ + ψ)
    filter_upwards [hφ, hψ] with y hφy hψy hinf e
    simp only [Pi.add_apply, hφy hinf e, hψy hinf e]
  zero_mem' := by
    show HasFiniteLevel p 0
    exact Eventually.of_forall fun _ _ _ => rfl
  smul_mem' := by
    intro a φ hφ
    change HasFiniteLevel p φ at hφ
    show HasFiniteLevel p (a • φ)
    filter_upwards [hφ] with y hy hinf e
    simp only [Pi.smul_apply, hy hinf e]

theorem mem_finiteLevelFunctions {φ : E → ℂ} :
    φ ∈ finiteLevelFunctions p ↔ HasFiniteLevel p φ :=
  Iff.rfl

/-- Near the identity, an element whose image has trivial archimedean component lies over the
standard compact subgroup: the finite component of the image lies in the open subgroup
`FiniteAdelicGL.standardIntegral`. -/
theorem eventually_mem_standardCompact (hp : Continuous p) :
    ∀ᶠ y in 𝓝 (1 : E), AdelicGL.infinite K r (p y) = 1 → p y ∈ standardCompact K r := by
  have hopen : IsOpen ((fun y : E => AdelicGL.finite K r (p y)) ⁻¹'
      (FiniteAdelicGL.standardIntegral K r : Set (FiniteAdelicGL K r))) :=
    (FiniteAdelicGL.standardIntegral K r).isOpen.preimage
      ((AdelicGL.finite K r).continuous.comp hp)
  have hone : (1 : E) ∈ (fun y : E => AdelicGL.finite K r (p y)) ⁻¹'
      (FiniteAdelicGL.standardIntegral K r : Set (FiniteAdelicGL K r)) := by
    simp only [Set.mem_preimage, map_one]
    exact (FiniteAdelicGL.standardIntegral K r).one_mem
  filter_upwards [hopen.mem_nhds hone] with y hy hinf
  refine (mem_standardCompact_iff K r (p y)).mpr ⟨?_, hy⟩
  rw [hinf]
  exact (standardInfiniteCompact K r).one_mem

/-- The flat family through a function of finite level consists of functions of finite level. -/
theorem HasFiniteLevel.flatBorelFamily (hp : Continuous p) {G : E → ℂ} (hG : HasFiniteLevel p G)
    (ν : Fin r → ℂ) : HasFiniteLevel p (flatBorelFamily p G ν) := by
  filter_upwards [hG, eventually_mem_standardCompact hp] with y hy hk hinf e
  have h := congrFun (flatBorelFamily_comp_right_of_mem_standardCompact p ν G (hk hinf)) e
  beta_reduce at h
  rw [← h]
  exact congrArg (fun G' => GenuineAutomorphic.flatBorelFamily p G' ν e)
    (funext fun x => hy hinf x)

/-- Every member of a flat family through a function of finite level has finite level. -/
theorem IsFlatBorelFamily.hasFiniteLevel (hp : Continuous p) {f : E → ℂ}
    {F : (Fin r → ℂ) → E → ℂ} (hF : IsFlatBorelFamily p f F) (hf : HasFiniteLevel p f)
    (ν : Fin r → ℂ) : HasFiniteLevel p (F ν) := by
  rw [hF.eq_flatBorelFamily]
  exact hf.flatBorelFamily hp ν

/-- The Borel intertwining integral of a function of finite level has finite level: right
translation passes through the integrand. -/
theorem HasFiniteLevel.borelIntertwiningIntegral {s : RationalGL K r →* E}
    (U : UnipotentLiftFamily p s) (μ : @Measure (Adeles K) (borel (Adeles K)))
    (w : Equiv.Perm (Fin r)) {G : E → ℂ} (hG : HasFiniteLevel p G) :
    HasFiniteLevel p (borelIntertwiningIntegral U μ w G) := by
  filter_upwards [hG] with y hy hinf e
  rw [← borelIntertwiningIntegral_comp_right]
  exact congrArg (fun G' => GenuineAutomorphic.borelIntertwiningIntegral U μ w G' e)
    (funext fun x => hy hinf x)

end Langlands.Covering.GenuineAutomorphic

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (μ : @Measure (Adeles K) (borel (Adeles K)))

/-- **Finite level of the normalized intertwining integrals.** For a function `f` of finite level
on the Kazhdan–Patterson cover (for instance `f ∈ 𝓕₀(ω)`) and the flat family `F` through `f`,
the function `kpNormalizedIntertwining w (F ν) ν`, that is `g ↦ I_w (F ν) g / ∏ᵢ ‖tᵢ‖^{(wν)ᵢ}`,
has finite level for every `ν`. -/
theorem kpNormalizedIntertwining_hasFiniteLevel (w : Equiv.Perm (Fin r))
    {f : D.cocycle.Extension → ℂ}
    (hf : letI := D.adelicTopology; HasFiniteLevel (kpNumberFieldAdelicProjection D) f)
    {F : (Fin r → ℂ) → D.cocycle.Extension → ℂ}
    (hF : IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F) (ν : Fin r → ℂ) :
    letI := D.adelicTopology
    HasFiniteLevel (kpNumberFieldAdelicProjection D)
      (kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (F ν) ν) := by
  let := D.adelicTopology
  have hp := kpNumberFieldAdelicProjection_continuous D hOpen hπ
  exact ((hF.hasFiniteLevel hp hf ν).borelIntertwiningIntegral
    (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ w).flatBorelFamily hp _

/-- **Reduction of `I_w : 𝓕₀(ω) → 𝓕₀(ʷω)` to archimedean smoothness.** Let `ω₁ = ʷω` be the
conjugate of `ω` by `σ(P_w)`, `f ∈ 𝓕₀(ω)`, `F` the flat family through `f`, and `μ` a Haar
measure on `𝔸_K` of covolume one. If `kpNormalizedIntertwining w (F ν) ν` is smooth in the
archimedean directions, it lies in `𝓕₀(ω₁)`: its finite level is
`kpNormalizedIntertwining_hasFiniteLevel`, continuity follows from archimedean smoothness and
finite level, and the transformation law and rational torus invariance are
`isBorelInducedLaw_kpNormalizedIntertwining`. -/
theorem kpNormalizedIntertwining_mem_kpEisensteinSections_of_isArchimedeanSmooth
    (hμ : IsCovolumeOneAdeleHaar μ)
    (w : Equiv.Perm (Fin r)) {ω ω₁ : kpPowerCenterPreimage D c →* ℂˣ}
    (hω : IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K w)) ω ω₁)
    {f : D.cocycle.Extension → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    {F : (Fin r → ℂ) → D.cocycle.Extension → ℂ}
    (hF : IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F) (ν : Fin r → ℂ)
    (hsmooth : letI := D.adelicTopology
      IsArchimedeanSmooth (kpNumberFieldAdelicProjection D)
        (kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (F ν) ν)) :
    kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (F ν) ν ∈
      kpEisensteinSections D c σ hOpen hπ hA hσ ω₁ := by
  let := D.adelicTopology
  have := D.adelic_isTopologicalGroup hOpen
  have hlevel := kpNormalizedIntertwining_hasFiniteLevel D hOpen hπ hA σ hσ μ w hf.1.2.2.1 hF ν
  exact kpNormalizedIntertwining_mem_kpEisensteinSections D c hOpen hπ hA σ hσ μ hμ w hω hf hF ν
    (continuous_of_archimedeanSmooth_of_hasFiniteLevel
      (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ) hsmooth hlevel)
    hsmooth hlevel

end Langlands.KazhdanPatterson
