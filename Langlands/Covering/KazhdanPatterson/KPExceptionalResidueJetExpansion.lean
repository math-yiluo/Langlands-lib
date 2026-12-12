import Langlands.Analysis.Meromorphic.LineJetDivision
import Langlands.Covering.KazhdanPatterson.KPExceptionalNormalizingFactor
import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerUniformReduction
import Langlands.Covering.KazhdanPatterson.KPEisensteinUniformHolomorphyStatement

/-!
# Exceptional residues as finite sums of jets

The expansion uses only one section, so it applies to continuations specified on a restricted
set of sections. Holomorphy of the normalized family supplies the divisibility needed to apply
`exists_lineJet_division` directly to a regularization.
-/

namespace Langlands.KazhdanPatterson

open Filter Set Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u w

section Expansion

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)

/-- Given an exceptional character and an arbitrary section set `S`, let the normalized family
through `f ∈ S` extend holomorphically on a common neighbourhood of zero, locally uniformly in
the group variable. If `G` regularizes the original family by a scalar `d` nonzero arbitrarily
close to zero, the residue at `f` is a single finite linear combination of line jets of `G`. -/
def KPExceptionalResidueJetExpansion : Prop :=
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinExponent D c ω l → IsKPAdelicExceptionalCharacter D c ω →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
      (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
    ∀ Λ : Fin r → Fin r → ℂ → ℂ, (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
    ∀ (S : Set (D.cocycle.Extension → ℂ))
      (Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)) (θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ),
      IsOpen U → Dense U → IsKPExceptionalResidue D S Λ Eis U θ →
      ∀ f ∈ S, ∀ [TopologicalSpace D.cocycle.Extension],
        IsLocallyUniformHolomorphicAt
          (fun ν g => (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
              Λ p.1 p.2 (n * (ν p.1 - ν p.2)))⁻¹ * Eis ν f g)
          {ν | ν ∈ U ∧ ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))} 0 →
      ∀ (W : Set (Fin r → ℂ)) (d : (Fin r → ℂ) → ℂ)
        (G : (Fin r → ℂ) → D.cocycle.Extension → ℂ),
        W ∈ 𝓝 0 → DifferentiableOn ℂ d W → (∃ᶠ ν in 𝓝 0, d ν ≠ 0) →
        (∀ g : D.cocycle.Extension, DifferentiableOn ℂ (fun ν => G ν g) W) →
        (∀ g : D.cocycle.Extension, ∀ ν ∈ W ∩ U, d ν * Eis ν f g = G ν g) →
        ∃ (e : Fin r → ℂ) (N : ℕ) (b : ℕ → ℂ), ∀ g,
          θ f g = ∑ i ∈ Finset.range N, b i * lineJet G 0 e i g

theorem kpExceptionalResidueJetExpansion : KPExceptionalResidueJetExpansion D c := by
  intro ω l hl hω χ hχ Λ hΛ S Eis U θ hUo hUd hθ f hf _ hnorm W d G hW hd hdne hG hGE
  obtain ⟨C, hCa, hCeq⟩ := hω.exists_analyticAt_normalizingFactor hl hχ hΛ
  obtain ⟨V, hV, H, hH, -, hHE⟩ := hnorm
  let T := {ν : Fin r → ℂ | ν ∈ U ∧ ∀ i j : Fin r, i < j →
    AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}
  have hΛm : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ :=
    fun i j hij => (hΛ i j hij).1
  have hTd : Dense T := by
    have ha : Dense {ν : Fin r → ℂ | ∀ i j : Fin r, i < j →
        AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))} := by
      simpa only [zero_add] using dense_setOf_forall_analyticAt_affine n 0 hΛm
    exact hUd.inter_of_isOpen_left ha hUo
  have hne : (𝓝[T] 0).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hTd 0)
  have hθH : θ f = H 0 := by
    funext g
    refine tendsto_nhds_unique (hθ f hf g)
      ((((hH g).continuousOn.continuousAt hV).tendsto.mono_left
        (nhdsWithin_le_nhds (s := T))).congr' ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hV] with ν hν hνV
    exact (hHE ν ⟨hνV, hν⟩ g).symm
  obtain ⟨B, hBsub, hBo, h0B⟩ := mem_nhds_iff.mp
    (inter_mem (inter_mem hW hV) (inter_mem hCa.eventually_analyticAt hCeq))
  have hBW : B ⊆ W := fun _ h => (hBsub h).1.1
  have hBV : B ⊆ V := fun _ h => (hBsub h).1.2
  have hCB : DifferentiableOn ℂ C B := fun _ h =>
    (hBsub h).2.1.differentiableAt.differentiableWithinAt
  have hdiv : ∀ g, ∀ ν ∈ B, C ν * G ν g = d ν * H ν g := by
    intro g
    have heq : EqOn (fun ν => C ν * G ν g) (fun ν => d ν * H ν g) (B ∩ T) := by
      rintro ν ⟨hb, hu, ha⟩
      simp only
      rw [← hGE g ν ⟨hBW hb, hu⟩, (hBsub hb).2.2 ha, ← hHE ν ⟨hBV hb, hu, ha⟩ g]
      ring
    exact heq.of_subset_closure (hCB.mul ((hG g).mono hBW)).continuousOn
      ((hd.mono hBW).mul ((hH g).mono hBV)).continuousOn inter_subset_left
      (hTd.open_subset_closure_inter hBo)
  obtain ⟨W', hW', H', hH', heq', e, hspan⟩ := exists_lineJet_division
    (G := G) (Gc := G) hBo h0B (fun g => (hG g).mono hBW) (fun g => (hG g).mono hBW)
    hCB (hd.mono hBW) hdne (fun _ _ _ _ _ h => h)
    (fun g => ⟨fun ν => H ν g, (hH g).mono hBV, hdiv g⟩)
  obtain ⟨N, b, hb⟩ := hspan 0 (mem_of_mem_nhds hW')
  refine ⟨e, N, b, fun g => ?_⟩
  rw [hθH, ← hb g]
  refine tendsto_nhds_unique_of_frequently_eq ((hH g).continuousOn.continuousAt hV).tendsto
    ((hH' g).continuousOn.continuousAt hW').tendsto ?_
  refine (hdne.and_eventually (inter_mem (hBo.mem_nhds h0B) hW')).mono ?_
  rintro ν ⟨hne, hb', hw'⟩
  exact mul_left_cancel₀ hne ((hdiv g ν hb').symm.trans (heq' ν hw' g).symm)

end Expansion

end Langlands.KazhdanPatterson

