import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLinearity
import Langlands.Covering.KazhdanPatterson.KPCoverBorelAutomorphy

/-! # Linearity of the exceptional residue on archimedean compact-finite sections -/

noncomputable section

set_option autoImplicit false

open scoped Manifold Topology

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.GeneralLinear NumberField
open Langlands.Global.PrimitiveAdelicHeight
open Langlands.Covering.GenuineAutomorphic Langlands.Analysis.Meromorphic
open NormalizedTwoCocycle.Extension (projection)
open GeneralLinear (BlockShape)

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D

variable (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ω : kpPowerCenterPreimage D c →* ℂˣ) {ε : A →* ℂˣ} {l : Fin r → ℝ}

local notation "S" => kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ ω

variable {Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
  {U : Set (Fin r → ℂ)}

include hOpen hπ hσ in
/-- The continued Eisenstein series is additive on the sections on its domain of holomorphy. -/
theorem kpContinuedEisenstein_add_kFinite (hω : IsKPEisensteinCharacter D c σ ε ω)
    (hl : IsKPEisensteinExponent D c ω l)
    (hchamber : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ S, ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
        Eis ν f = kpEisensteinSeries D σ (F ν))
    (hmero : ∀ f ∈ S, ∀ g : D.cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U)
    {f f' : E → ℂ} (hf : f ∈ S) (hf' : f' ∈ S) {ν : Fin r → ℂ} (hν : ν ∈ U) (g : E) :
    Eis ν (f + f') g = Eis ν f g + Eis ν f' g := by
  have hff' : f + f' ∈ S := Submodule.add_mem _ hf hf'
  refine (hmero _ hff' g).eq_of_eqOn_isOpen ((hmero f hf g).add_sameDomain (hmero f' hf' g))
    (isOpen_setOf_isKPEisensteinDominant l) (nonempty_setOf_isKPEisensteinDominant l) ?_ ν hν hν
  intro z hz _ _
  have hz' : IsKPEisensteinDominant (fun i => l i + (z i).re) := hz
  change Eis z (f + f') g = Eis z f g + Eis z f' g
  rw [hchamber z hz' _ hff' _ (isFlatBorelFamily_flatBorelFamily p _),
    hchamber z hz' f hf _ (isFlatBorelFamily_flatBorelFamily p f),
    hchamber z hz' f' hf' _ (isFlatBorelFamily_flatBorelFamily p f'),
    kpEisensteinSeries_flatBorelFamily_add D c hOpen hπ hA σ hσ ω hω hl hz' hf.1 hf'.1]
  rfl

/-- The continued Eisenstein series is homogeneous on the sections on its domain of
holomorphy. -/
theorem kpContinuedEisenstein_smul_kFinite
    (hchamber : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ S, ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
        Eis ν f = kpEisensteinSeries D σ (F ν))
    (hmero : ∀ f ∈ S, ∀ g : D.cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U)
    (a : ℂ) {f : E → ℂ} (hf : f ∈ S) {ν : Fin r → ℂ} (hν : ν ∈ U) (g : E) :
    Eis ν (a • f) g = a * Eis ν f g := by
  have haf : a • f ∈ S := Submodule.smul_mem _ a hf
  rw [mul_comm]
  refine (hmero _ haf g).eq_of_eqOn_isOpen ((hmero f hf g).mul_const a)
    (isOpen_setOf_isKPEisensteinDominant l) (nonempty_setOf_isKPEisensteinDominant l) ?_ ν hν hν
  intro z hz _ _
  have hz' : IsKPEisensteinDominant (fun i => l i + (z i).re) := hz
  change Eis z (a • f) g = Eis z f g * a
  rw [hchamber z hz' _ haf _ (isFlatBorelFamily_flatBorelFamily p _),
    hchamber z hz' f hf _ (isFlatBorelFamily_flatBorelFamily p f),
    kpEisensteinSeries_flatBorelFamily_smul D σ a f z, mul_comm]
  rfl

variable {Λ : Fin r → Fin r → ℂ → ℂ} {θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}

/-- A residue of a series additive on the sections over its domain is additive. -/
theorem IsKPExceptionalResidue.map_add_kFinite (hθ : IsKPExceptionalResidue D S Λ Eis U θ)
    (hne : (𝓝[{ν | ν ∈ U ∧ ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}]
      (0 : Fin r → ℂ)).NeBot)
    {f f' : E → ℂ} (hf : f ∈ S) (hf' : f' ∈ S)
    (hadd : ∀ ν ∈ U, ∀ g : E, Eis ν (f + f') g = Eis ν f g + Eis ν f' g) :
    θ (f + f') = θ f + θ f' := by
  have := hne
  funext g
  refine tendsto_nhds_unique (hθ _ (Submodule.add_mem _ hf hf') g)
    (((hθ f hf g).add (hθ f' hf' g)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ν hν
  rw [hadd ν hν.1 g, mul_add]

/-- A residue of a series homogeneous on the sections over its domain is homogeneous. -/
theorem IsKPExceptionalResidue.map_smul_kFinite (hθ : IsKPExceptionalResidue D S Λ Eis U θ)
    (hne : (𝓝[{ν | ν ∈ U ∧ ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}]
      (0 : Fin r → ℂ)).NeBot)
    (a : ℂ) {f : E → ℂ} (hf : f ∈ S)
    (hsmul : ∀ ν ∈ U, ∀ g : E, Eis ν (a • f) g = a * Eis ν f g) :
    θ (a • f) = a • θ f := by
  have := hne
  funext g
  refine tendsto_nhds_unique (hθ _ (Submodule.smul_mem _ a hf) g) (((hθ f hf g).const_mul a).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ν hν
  rw [hsmul ν hν.1 g]
  ring

include hOpen hπ hσ in
/-- The residue of the given continuation is linear on the compact-finite section space. -/
theorem IsKPExceptionalResidue.map_add_smul_kFinite (hω : IsKPEisensteinCharacter D c σ ε ω)
    (hl : IsKPEisensteinExponent D c ω l)
    (hchamber : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ S, ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
        Eis ν f = kpEisensteinSeries D σ (F ν))
    (hmero : ∀ f ∈ S, ∀ g : D.cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U)
    (hΛ : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ)
    (hθ : IsKPExceptionalResidue D S Λ Eis U θ) :
    (∀ f ∈ S, ∀ f' ∈ S, θ (f + f') = θ f + θ f') ∧ ∀ (a : ℂ), ∀ f ∈ S, θ (a • f) = a • θ f := by
  have hUd : Dense U := (hmero 0 (Submodule.zero_mem _) 1).2.1
  have hne := neBot_nhdsWithin_kpExceptionalResidueDomain n hΛ hUd
  refine ⟨fun f hf f' hf' => hθ.map_add_kFinite D c hOpen hπ hA σ hσ ω hne hf hf' fun ν hν g =>
    kpContinuedEisenstein_add_kFinite D c hOpen hπ hA σ hσ ω hω hl hchamber hmero hf hf' hν g,
    fun a f hf => hθ.map_smul_kFinite D c hOpen hπ hA σ hσ ω hne a hf fun ν hν g =>
    kpContinuedEisenstein_smul_kFinite D c hOpen hπ hA σ hσ ω hchamber hmero a hf hν g⟩

end Langlands.KazhdanPatterson
