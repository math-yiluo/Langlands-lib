import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResidueFiniteEquivariance
import Langlands.Covering.KazhdanPatterson.KPIntertwiningInducedLaw

/-!
# The left transformation law of the exceptional long residue

Kazhdan and Patterson (§II.1, pp. 113–114) regard the normalized long intertwining operator
`Ĩ_{w₀}(·, ω)` as a map from `𝓕₀(ω)` to the space induced from the conjugate character `ʷ⁰ω`. This
module proves the corresponding left transformation law for the data of
`KPExceptionalLongResidueLocalFactorizationProperties`: for `f ∈ 𝓕₀(ω)` the function `Ĩ f`
satisfies `IsBorelInducedLaw` for the conjugate `ω₁` of `ω` by `σ(P_{w₀})`.

In the chamber where `l + Re ν - ρ` is dominant (`IsKPEisensteinDominant`, `ρ` the half sum of
the positive roots) `Iw ν f` is the height-normalized intertwining integral
`kpNormalizedIntertwining w₀ (F ν) ν`, whose law is `isBorelInducedLaw_kpNormalizedIntertwining`.
Every law of the form `Iw ν f g₁ = κ Iw ν f g₂` that holds in the chamber holds on the domain of
holomorphy by the identity theorem, and passes to the normalized limit
(`kpLongResidue_apply_eq_const_mul`).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.GeneralLinear _root_.MeasureTheory NumberField
open Langlands.Covering.GenuineAutomorphic Langlands.Analysis.Meromorphic
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ω : kpPowerCenterPreimage D c →* ℂˣ)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "L" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ ω

/-- **Laws in the chamber pass to the normalized limit.** Let `ν ↦ Iw ν f g` be meromorphic with
domain of holomorphy `V` for every `f ∈ 𝓕₀(ω)` and every `g`, and let `Ĩ` be a limit of `Iw` at
`0` normalized as the residues along a nontrivial filter. If `Iw ν f g₁ = κ Iw ν f g₂` whenever
`l + Re ν - ρ` is in the open dominant chamber, then `Ĩ f g₁ = κ Ĩ f g₂`. -/
theorem kpLongResidue_apply_eq_const_mul {l : Fin r → ℝ} {Λ : Fin r → Fin r → ℂ → ℂ}
    {Iw : (Fin r → ℂ) → (E → ℂ) → E → ℂ} {V : Set (Fin r → ℂ)}
    (hmero : ∀ f ∈ S, ∀ g : E, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Iw ν f g) V)
    (hfilter : NeBot (𝓝[{ν : Fin r → ℂ | ν ∈ V ∧
      ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}] 0))
    {Ĩ : (E → ℂ) → E → ℂ} (hres : IsKPExceptionalResidue D S Λ Iw V Ĩ)
    {f : E → ℂ} (hf : f ∈ S) {g₁ g₂ : E} {κ : ℂ}
    (h : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      Iw ν f g₁ = κ * Iw ν f g₂) :
    Ĩ f g₁ = κ * Ĩ f g₂ := by
  have hV : ∀ ν ∈ V, Iw ν f g₁ = κ * Iw ν f g₂ := fun ν hν =>
    ((hmero f hf g₁).eq_of_eqOn_isOpen ((hmero f hf g₂).mul_const κ)
      (isOpen_setOf_isKPEisensteinDominant l) (nonempty_setOf_isKPEisensteinDominant l)
      (fun ν' hν' _ _ => (h ν' hν').trans (mul_comm _ _)) ν hν hν).trans (mul_comm _ _)
  have := hfilter
  refine tendsto_nhds_unique (hres f hf g₁) (((hres f hf g₂).const_mul κ).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ν hν
  rw [hV ν hν.1]
  ring

/-- When `l + Re ν - ρ` is in the open dominant chamber, `Iw ν f` is the height-normalized long
intertwining integral
`kpNormalizedIntertwining w₀ (F ν) ν` of the flat family `F` through `f`. -/
theorem kpLongIntertwining_eq_kpNormalizedIntertwining
    {μ : @Measure (Adeles K) (borel (Adeles K))} {l : Fin r → ℝ}
    {Iw : (Fin r → ℂ) → (E → ℂ) → E → ℂ}
    (hchamber : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ S, ∀ (g : E) (t : Fin r → Ideles K), IsBorelIwasawaDiagonal (p g) t →
        letI := D.adelicTopology
        borelIntertwiningIntegral L μ Fin.revPerm (flatBorelFamily p f ν) g =
          borelHeightCharacter (fun i => ν (Fin.rev i)) t * Iw ν f g)
    {ν : Fin r → ℂ} (hν : IsKPEisensteinDominant (fun i => l i + (ν i).re))
    {f : E → ℂ} (hf : f ∈ S) (g : E) :
    Iw ν f g = kpNormalizedIntertwining D hOpen hπ hA σ hσ μ Fin.revPerm
      (flatBorelFamily p f ν) ν g := by
  obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
  have h1 := hchamber ν hν f hf g t ht
  have h2 := borelIntertwiningIntegral_eq_mul_kpNormalizedIntertwining D hOpen hπ hA σ hσ μ
    Fin.revPerm (flatBorelFamily p f ν) ν ht
  have hrev : (fun i => ν ((Fin.revPerm : Equiv.Perm (Fin r))⁻¹ i)) = fun i => ν (Fin.rev i) := by
    funext i
    simp [Equiv.Perm.inv_def, Fin.revPerm_symm]
  rw [hrev, h1] at h2
  have hH : borelHeightCharacter (fun i => ν (Fin.rev i)) t ≠ 0 := by
    rw [borelHeightCharacter_eq_exp_sum]
    exact Complex.exp_ne_zero _
  exact mul_left_cancel₀ hH h2

/-- **The left transformation law of the normalized long intertwining operator.** Let `ω₁` be the
conjugate of `ω` by `σ(P_{w₀})` and `μ` a Haar measure of covolume one. For the data of
`KPExceptionalLongResidueLocalFactorizationProperties` (with a nontrivial residue filter) and every
`f ∈ 𝓕₀(ω)`, the function `Ĩ f` satisfies the left transformation law of `𝓕₀(ω₁)`:
`Ĩ f (m e) = ω₁(m) δ^{1/2}(m) Ĩ f e` for `m` in the preimage of the power center and
`Ĩ f (u e) = Ĩ f e` for the unipotent lifts `u`. -/
theorem isBorelInducedLaw_kpLongResidue
    {μ : @Measure (Adeles K) (borel (Adeles K))} (hμ : IsCovolumeOneAdeleHaar μ)
    {ω₁ : kpPowerCenterPreimage D c →* ℂˣ}
    (hω₁ : IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm)) ω ω₁)
    {l : Fin r → ℝ} {Λ : Fin r → Fin r → ℂ → ℂ}
    {Iw : (Fin r → ℂ) → (E → ℂ) → E → ℂ} {V : Set (Fin r → ℂ)}
    (hchamber : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ S, ∀ (g : E) (t : Fin r → Ideles K), IsBorelIwasawaDiagonal (p g) t →
        letI := D.adelicTopology
        borelIntertwiningIntegral L μ Fin.revPerm (flatBorelFamily p f ν) g =
          borelHeightCharacter (fun i => ν (Fin.rev i)) t * Iw ν f g)
    (hmero : ∀ f ∈ S, ∀ g : E, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Iw ν f g) V)
    (hfilter : NeBot (𝓝[{ν : Fin r → ℂ | ν ∈ V ∧
      ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}] 0))
    {Ĩ : (E → ℂ) → E → ℂ} (hres : IsKPExceptionalResidue D S Λ Iw V Ĩ)
    {f : E → ℂ} (hf : f ∈ S) :
    letI := D.adelicTopology
    IsBorelInducedLaw p L (kpPowerCenterPreimage D c) (kpPowerCenterPreimage_le_borelPreimage D c)
      ω₁ (Ĩ f) := by
  let _ := D.adelicTopology
  have hlaw := fun ν => (isBorelInducedLaw_kpNormalizedIntertwining D c hOpen hπ hA σ hσ μ hμ
    Fin.revPerm hω₁ hf (isFlatBorelFamily_flatBorelFamily _ f) ν).1
  have heq := fun {ν : Fin r → ℂ} (hν : IsKPEisensteinDominant (fun i => l i + (ν i).re)) =>
    kpLongIntertwining_eq_kpNormalizedIntertwining D c hOpen hπ hA σ hσ ω hchamber hν hf
  refine ⟨fun m e => ?_, fun hab x e => ?_⟩
  · refine kpLongResidue_apply_eq_const_mul D c hOpen hπ hA σ hσ ω (l := l) hmero hfilter hres hf
      (fun ν hν => ?_)
    rw [heq hν, heq hν, (hlaw ν).1 m e]
  · refine (kpLongResidue_apply_eq_const_mul D c hOpen hπ hA σ hσ ω (l := l) hmero hfilter hres hf
      (κ := 1) (fun ν hν => ?_)).trans (one_mul _)
    rw [heq hν, heq hν, (hlaw ν).2 hab x e, one_mul]

end Langlands.KazhdanPatterson
