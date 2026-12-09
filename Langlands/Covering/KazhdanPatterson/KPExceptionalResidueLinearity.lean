import Langlands.Covering.GenuineBorelIwasawaHeight
import Langlands.Covering.KazhdanPatterson.KPEisensteinAbsoluteConvergenceProof
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatBorelExpansion
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLimit

/-!
# Linearity of the exceptional Eisenstein residue

On the space `𝓕₀(ω)` of sections, the Eisenstein series of the flat family through a section is
additive and homogeneous in the section wherever `λ + Re ν - ρ` lies in the open dominant chamber,
where the series converges absolutely. By the identity theorem the continued Eisenstein series
`Eis ν f` is additive and homogeneous in `f` on its domain of holomorphy `U`. A residue `θ` of
`Eis` at `0` (`IsKPExceptionalResidue`) is a limit along the residue filter, the neighbourhoods of
`0` within the points of `U` where every normalizing L-function `Λ i j` is analytic at
`n (ν_i - ν_j)`. Whenever this filter is nontrivial, `θ` is additive and homogeneous as well, by uniqueness of
limits. In the main theorem `IsKPExceptionalResidue.map_add_smul` the filter is nontrivial because
every `Λ i j` (`i < j`) is meromorphic on `ℂ` and `U` is dense; without such a hypothesis the filter
can be trivial, and then every `θ` is a residue.
-/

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

/-- The Eisenstein series of the flat family is homogeneous in the section, at every parameter. -/
theorem kpEisensteinSeries_flatBorelFamily_smul (σ : RationalGL K r →* D.cocycle.Extension)
    (a : ℂ) (f : E → ℂ) (ν : Fin r → ℂ) :
    kpEisensteinSeries D σ (flatBorelFamily p (a • f) ν) =
      a • kpEisensteinSeries D σ (flatBorelFamily p f ν) := by
  funext e
  change (∑' q : RationalParabolicCosets K (BlockShape.singletons r),
      flatBorelFamily p (a • f) ν (σ (Quotient.out q) * e)) =
    a * ∑' q : RationalParabolicCosets K (BlockShape.singletons r),
      flatBorelFamily p f ν (σ (Quotient.out q) * e)
  rw [← tsum_mul_left]
  congr 1
  funext q
  simp only [flatBorelFamily, Pi.smul_apply, smul_eq_mul]
  ring

variable (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ω : kpPowerCenterPreimage D c →* ℂˣ) {ε : A →* ℂˣ} {l : Fin r → ℝ}

local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ ω

include hOpen hπ hσ in
/-- In the open dominant chamber, the series of the flat family through a section converges
absolutely at every point. -/
theorem summable_kpEisenstein_flatBorelFamily (hω : IsKPEisensteinCharacter D c σ ε ω)
    (hl : IsKPEisensteinExponent D c ω l) {ν : Fin r → ℂ}
    (hν : IsKPEisensteinDominant (fun i => l i + (ν i).re)) {f : E → ℂ} (hf : f ∈ S) (e : E) :
    Summable fun q : RationalParabolicCosets K (BlockShape.singletons r) =>
      flatBorelFamily p f ν (σ (Quotient.out q) * e) := by
  let := D.adelicTopology
  obtain ⟨b, hb, hbound⟩ := exists_kpEisensteinSummableMajorant_of_sphericalBound D hOpen hπ σ hσ
    hν ((kpEisensteinSection_exists_norm_le_iwasawaWeight D hA hOpen hπ c σ hσ hω hl
      hf).flatBorelFamily D ν) {e} isCompact_singleton
  exact (hb.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun q => hbound q e (Set.mem_singleton e))).of_norm

include hOpen hπ hσ in
/-- In the open dominant chamber, the Eisenstein series of the flat family is additive on the
sections. -/
theorem kpEisensteinSeries_flatBorelFamily_add (hω : IsKPEisensteinCharacter D c σ ε ω)
    (hl : IsKPEisensteinExponent D c ω l) {ν : Fin r → ℂ}
    (hν : IsKPEisensteinDominant (fun i => l i + (ν i).re)) {f f' : E → ℂ} (hf : f ∈ S)
    (hf' : f' ∈ S) :
    kpEisensteinSeries D σ (flatBorelFamily p (f + f') ν) =
      kpEisensteinSeries D σ (flatBorelFamily p f ν) +
        kpEisensteinSeries D σ (flatBorelFamily p f' ν) := by
  funext e
  have h₁ := summable_kpEisenstein_flatBorelFamily D c hOpen hπ hA σ hσ ω hω hl hν hf e
  have h₂ := summable_kpEisenstein_flatBorelFamily D c hOpen hπ hA σ hσ ω hω hl hν hf' e
  change (∑' q : RationalParabolicCosets K (BlockShape.singletons r),
      flatBorelFamily p (f + f') ν (σ (Quotient.out q) * e)) =
    (∑' q : RationalParabolicCosets K (BlockShape.singletons r),
      flatBorelFamily p f ν (σ (Quotient.out q) * e)) +
    ∑' q : RationalParabolicCosets K (BlockShape.singletons r),
      flatBorelFamily p f' ν (σ (Quotient.out q) * e)
  rw [← h₁.tsum_add h₂]
  congr 1
  funext q
  simp only [flatBorelFamily, Pi.add_apply, mul_add]

variable {Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
  {U : Set (Fin r → ℂ)}

include hOpen hπ hσ in
/-- The continued Eisenstein series is additive on the sections on its domain of holomorphy. -/
theorem kpContinuedEisenstein_add (hω : IsKPEisensteinCharacter D c σ ε ω)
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
    kpEisensteinSeries_flatBorelFamily_add D c hOpen hπ hA σ hσ ω hω hl hz' hf hf']
  rfl

/-- The continued Eisenstein series is homogeneous on the sections on its domain of
holomorphy. -/
theorem kpContinuedEisenstein_smul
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
theorem IsKPExceptionalResidue.map_add (hθ : IsKPExceptionalResidue D S Λ Eis U θ)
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
theorem IsKPExceptionalResidue.map_smul (hθ : IsKPExceptionalResidue D S Λ Eis U θ)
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
/-- **Linearity of the residue.** If `Eis` satisfies the defining properties of the continued
Eisenstein series on `𝓕₀(ω)` with domain of holomorphy `U`, and every `Λ i j` (`i < j`) is
meromorphic on `ℂ`, then every residue `θ` of `Eis` at `0` on `𝓕₀(ω)` is additive and homogeneous
on `𝓕₀(ω)`. -/
theorem IsKPExceptionalResidue.map_add_smul (hω : IsKPEisensteinCharacter D c σ ε ω)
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
  refine ⟨fun f hf f' hf' => hθ.map_add D c hOpen hπ hA σ hσ ω hne hf hf' fun ν hν g =>
    kpContinuedEisenstein_add D c hOpen hπ hA σ hσ ω hω hl hchamber hmero hf hf' hν g,
    fun a f hf => hθ.map_smul D c hOpen hπ hA σ hσ ω hne a hf fun ν hν g =>
    kpContinuedEisenstein_smul D c hOpen hπ hA σ hσ ω hchamber hmero a hf hν g⟩

end Langlands.KazhdanPatterson
