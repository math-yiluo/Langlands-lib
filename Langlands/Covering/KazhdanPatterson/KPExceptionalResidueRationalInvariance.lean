import Langlands.Analysis.Meromorphic.ScalarIdentity
import Langlands.Covering.GenuineBorelIwasawaHeight
import Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationFromConstantTerm
import Langlands.Covering.KazhdanPatterson.KPEisensteinBorelInvarianceProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueStatement

/-! # Rational invariance of the exceptional Eisenstein residue -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.GeneralLinear NumberField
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
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ ω

/-- The Eisenstein series of a flat section is invariant under the lifted rational group. -/
theorem kpEisensteinFlatFamily_rationalInvariant {f : E → ℂ} (hf : f ∈ S) (ν : Fin r → ℂ) :
    IsRationalInvariant σ (kpEisensteinSeries D σ (flatBorelFamily p f ν)) := by
  have hB := kpEisensteinSectionsBorelInvariance K n r A D c hOpen hπ hA σ hσ ω f hf
  intro γ g
  exact genuineEisensteinSeries_rational_mul (s := σ) (B := BlockShape.singletons r)
    (fun δ hδ e => flatBorelFamily_rational_borel_mul hσ hB ν hδ e) γ g

variable (l : Fin r → ℝ)
  (Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
  (V : Set (Fin r → ℂ))

/-- Rational invariance extends from the dominant chamber to the common holomorphy domain. -/
theorem kpEisensteinContinuation_rationalInvariant
    (hchamber : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ S, Eis ν f = kpEisensteinSeries D σ (flatBorelFamily p f ν))
    (hmero : ∀ f ∈ S, ∀ g : E, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) V)
    {f : E → ℂ} (hf : f ∈ S) {ν : Fin r → ℂ} (hν : ν ∈ V) :
    IsRationalInvariant σ (Eis ν f) := by
  let W : Set (Fin r → ℂ) := {ν | IsKPEisensteinDominant (fun i => l i + (ν i).re)}
  have hW : IsOpen W := by
    have heq : W = (borelZeroSumProjection r) ⁻¹' kpEisensteinZeroSumDominantChamber l := by
      ext z
      change IsKPEisensteinDominant (fun i => l i + (z i).re) ↔
        IsKPEisensteinDominant (fun i => l i + ((borelZeroSumProjection r z).val i).re)
      simp only [IsKPEisensteinDominant, borelZeroSumProjection_apply, Complex.sub_re]
      constructor <;> intro H i j hij <;> have h := H i j hij <;> linarith
    rw [heq]
    exact (kpEisensteinZeroSumDominantChamber_isOpen l).preimage (borelZeroSumProjection r).continuous
  have hWne : W.Nonempty := by
    obtain ⟨z, hz⟩ := kpEisensteinZeroSumDominantChamber_nonempty l
    exact ⟨z.val, hz⟩
  intro γ g
  have hWagree : Set.EqOn (fun z => Eis z f (σ γ * g)) (fun z => Eis z f g) (W ∩ (V ∩ V)) := by
    intro z hz
    change Eis z f (σ γ * g) = Eis z f g
    rw [hchamber z hz.1 f hf]
    exact kpEisensteinFlatFamily_rationalInvariant D c hOpen hπ hA σ hσ ω hf z γ g
  have heq := (hmero f hf (σ γ * g)).eqOn_of_eqOn_open (hmero f hf g) hW hWne hWagree
  exact heq ⟨hν, hν⟩

/-- A normalized Eisenstein limit on a nontrivial residue filter preserves rational invariance. -/
abbrev KPExceptionalResidueRationalInvariance (Λ : Fin r → Fin r → ℂ → ℂ) : Prop :=
  (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
    ∀ f ∈ S, Eis ν f = kpEisensteinSeries D σ (flatBorelFamily p f ν)) →
  (∀ f ∈ S, ∀ g : E, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) V) →
  NeBot (𝓝[{ν : Fin r → ℂ | ν ∈ V ∧
    ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}] 0) →
  ∀ θ : (E → ℂ) → E → ℂ, IsKPExceptionalResidue D S Λ Eis V θ →
    ∀ f ∈ S, IsRationalInvariant σ (θ f)

theorem kpExceptionalResidueRationalInvariance (Λ : Fin r → Fin r → ℂ → ℂ) :
    KPExceptionalResidueRationalInvariance D c hOpen hπ hA σ hσ ω l Eis V Λ := by
  intro hchamber hmero hfilter θ hresidue f hf γ g
  let := hfilter
  let B : Set (Fin r → ℂ) := {ν | ν ∈ V ∧
    ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}
  let norm (ν : Fin r → ℂ) :=
    (∏ ij ∈ Finset.univ.filter (fun ij : Fin r × Fin r => ij.1 < ij.2),
      Λ ij.1 ij.2 (n * (ν ij.1 - ν ij.2)))⁻¹
  have heq : (fun ν => norm ν * Eis ν f (σ γ * g)) =ᶠ[𝓝[B] 0]
      (fun ν => norm ν * Eis ν f g) := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : Fin r → ℂ)) (s := B)] with ν hν
    exact congrArg (norm ν * ·)
      (kpEisensteinContinuation_rationalInvariant D c hOpen hπ hA σ hσ ω l Eis V
        hchamber hmero hf hν.1 γ g)
  exact tendsto_nhds_unique ((hresidue f hf (σ γ * g)).congr' heq) (hresidue f hf g)

end Langlands.KazhdanPatterson
