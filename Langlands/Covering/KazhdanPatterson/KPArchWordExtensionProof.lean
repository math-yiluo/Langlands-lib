import Langlands.Covering.KazhdanPatterson.KPArchWordExtensionStatement
import Langlands.Covering.KazhdanPatterson.KPArchTestSquareProof
import Langlands.Analysis.TraceClassIdealProof

/-! # Extending trace and Hecke word identities along the correlation span -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.KazhdanPatterson
open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open RankTwoMoments
open scoped Manifold ContDiff _root_.InnerProductSpace Classical

attribute [local irreducible] IsTraceClass leftModulus operatorTrace

namespace ArchWordExtension

variable {T : Type} [AddCommGroup T] [Module ℂ T] {C : T → T}

/-- Each sum uses at most the union of the two supports, so one can take
pointwise maxima of the bounds on the Satake traces. -/
private theorem propagate (hspan : ∀ b, b ∈ Submodule.span ℂ (Set.range C))
    {W I X : Type} (z : X → W → Pair) (y : W → Pair) (i : I → X)
    (w : X → T →ₗ[ℂ] ℂ) (t : List (W × ℕ × ℤ) → T →ₗ[ℂ] ℂ) (q : I → T →ₗ[ℂ] ℂ)
    (h : ∀ s, KPDiscreteWordSum z (fun x => w x (C s)) (fun l => t l (C s)) ∧
      KPDiscreteWordFibre z (fun x => w x (C s)) y i ∧ ∀ k, w (i k) (C s) = q k (C s))
    (b : T) : KPDiscreteWordSum z (fun x => w x b) (fun l => t l b) ∧
      KPDiscreteWordFibre z (fun x => w x b) y i ∧ ∀ k, w (i k) b = q k b := by
  have hb := hspan b
  induction hb using Submodule.span_induction with
  | mem _ hm => obtain ⟨s,rfl⟩ := hm; exact h s
  | zero =>
    refine ⟨⟨⟨0, by simp⟩, fun l => ?_⟩, ⟨(h 0).2.1.1, by simp⟩, by simp⟩
    simp
  | add b u _ _ hb hu =>
    obtain ⟨⟨⟨R,hR⟩,hS⟩,⟨hi,hF⟩,hq⟩ := hb
    obtain ⟨⟨⟨R',hR'⟩,hS'⟩,⟨_,hF'⟩,hq'⟩ := hu
    have hs (x : X) (hx : w x (b + u) ≠ 0) : w x b ≠ 0 ∨ w x u ≠ 0 := by
      by_contra! he
      exact hx (by rw [map_add, he.1, he.2, add_zero])
    refine ⟨⟨⟨fun v => max (R v) (R' v), ?_⟩, ?_⟩, ⟨hi, ?_⟩, ?_⟩
    · intro x hx v
      rcases hs x hx with hm | hm
      · exact ⟨(hR x hm v).1, le_max_of_le_left (hR x hm v).2⟩
      · exact ⟨(hR' x hm v).1, le_max_of_le_right (hR' x hm v).2⟩
    · intro l
      simpa only [map_add, mul_add] using (hS l).add (hS' l)
    · intro x hx
      exact (hs x hx).elim (hF x) (hF' x)
    · intro k
      rw [map_add, map_add, hq, hq']
  | smul a b _ hb =>
    obtain ⟨⟨⟨R,hR⟩,hS⟩,⟨hi,hF⟩,hq⟩ := hb
    have hs (x : X) (hx : w x (a • b) ≠ 0) : w x b ≠ 0 := by
      intro he
      exact hx (by rw [map_smul, he, smul_zero])
    refine ⟨⟨⟨R, fun x hx => hR x (hs x hx)⟩, ?_⟩, ⟨hi, fun x hx => hF x (hs x hx)⟩, ?_⟩
    · intro l
      simp only [map_smul, smul_eq_mul, mul_left_comm (word l _ ) a]
      exact (hS l).mul_left a
    · intro k
      rw [map_smul, map_smul, hq]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem onSpan (hspan : ∀ b, b ∈ Submodule.span ℂ (Set.range C))
    (Z : T →ₗ[ℂ] (H →L[ℂ] H)) (h : ∀ s, IsTraceClass (Z (C s)))
    (b : T) : IsTraceClass (Z b) := by
  have hb := hspan b
  induction hb using Submodule.span_induction with
  | mem _ hm => obtain ⟨s,rfl⟩ := hm; exact h s
  | zero => rw [map_zero]; exact isTraceClass_zero
  | add b u _ _ hb hu => rw [map_add]; exact isTraceClass_add _ _ hb hu
  | smul a b _ hb => rw [map_smul]; exact isTraceClass_smul _ _ hb

private def linearTrace (Z : T →ₗ[ℂ] (H →L[ℂ] H)) (h : ∀ b, IsTraceClass (Z b)) : T →ₗ[ℂ] ℂ where
  toFun b := operatorTrace (Z b)
  map_add' b u := by rw [map_add, operatorTrace_add _ _ (h b) (h u)]
  map_smul' a b := by rw [map_smul, operatorTrace_smul _ _ (h b)]; rfl

private def linearWeight (D : Set (Submodule ℂ H)) (Z : T →ₗ[ℂ] (H →L[ℂ] H))
    (h : ∀ b, IsTraceClass (Z b)) (X : Submodule ℂ H) : T →ₗ[ℂ] ℂ where
  toFun b := kpDiscreteTraceWeight D (Z b) X
  map_add' b u := by
    unfold kpDiscreteTraceWeight
    split
    next hx =>
      let : CompleteSpace X := hx.2.completeSpace_coe
      dsimp only
      rw [map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      exact operatorTrace_add _ _ (isTraceClass_compression X _ (h b))
        (isTraceClass_compression X _ (h u))
    next => simp
  map_smul' a b := by
    unfold kpDiscreteTraceWeight
    split
    next hx =>
      let : CompleteSpace X := hx.2.completeSpace_coe
      dsimp only
      rw [map_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
      exact operatorTrace_smul _ _ (isTraceClass_compression X _ (h b))
    next => simp

private def linearWord (Z : T →ₗ[ℂ] (H →L[ℂ] H)) (h : ∀ b, IsTraceClass (Z b))
    (J : H →L[ℂ] H) (c : ℂ) : T →ₗ[ℂ] ℂ where
  toFun b := c * operatorTrace (J ∘L Z b)
  map_add' b u := by
    rw [map_add, ContinuousLinearMap.comp_add, operatorTrace_add _ _
      (isTraceClass_postcomp _ _ (h b)) (isTraceClass_postcomp _ _ (h u)), mul_add]
  map_smul' a b := by
    rw [map_smul, ContinuousLinearMap.comp_smul, operatorTrace_smul _ _
      (isTraceClass_postcomp _ _ (h b)), mul_left_comm]; rfl

private theorem extendFactor {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (hspan : ∀ b, b ∈ Submodule.span ℂ (Set.range (kpManifoldCorrelation (E := E) μ)))
    (p : ManifoldTestFunction 𝓘(ℝ, E) G → ℂ) (hp : KPManifoldTraceFactor 𝓘(ℝ, E) μ p) :
    ∃ P : ManifoldTestFunction 𝓘(ℝ, E) G →ₗ[ℂ] ℂ,
      (∀ s, P (kpManifoldCorrelation μ s) = p s) ∧
      ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V) (_ : CompleteSpace V)
        (σ : G →* (V →L[ℂ] V)) (hc : IsContinuousRepresentation σ),
        (∀ g x y, ⟪σ g x, σ g y⟫_ℂ = ⟪x, y⟫_ℂ) ∧ IsTopologicallyIrreducible σ ∧
        ∀ b, let L := integratedManifoldTestAction 𝓘(ℝ, E) σ hc μ b
             IsTraceClass L ∧ P b = operatorTrace L := by
  obtain ⟨V,nV,iV,cV,σ,hc,hu,hir,hp⟩ := hp
  let M := integratedManifoldTestAction 𝓘(ℝ, E) σ hc μ
  have he (s) : M (kpManifoldCorrelation μ s) = (M s).adjoint ∘L M s :=
    integrated_kpManifoldCorrelation μ σ hc hu s
  have hM : ∀ b, IsTraceClass (M b) :=
    onSpan hspan M (fun s => by rw [he]; exact (hp s).1)
  refine ⟨linearTrace M hM, ?_, V,nV,iV,cV,σ,hc,hu,hir,fun b => ⟨hM b,rfl⟩⟩
  intro s
  change operatorTrace (M (kpManifoldCorrelation μ s)) = p s
  rw [he]
  exact (hp s).2.symm

end ArchWordExtension

open ArchWordExtension in
/-- Extend the square identities to all archimedean tests, with the same label
and outside indexing, and recover the value on the central projection. -/
theorem kpArchWordExtension : KPArchWordExtensionStatement := by
  intro E _ _ _ G _ _ _ _ _ _ _ _ _ _ μ _ A _ _ j ε T C B hspan
    H _ _ _ D W I F i z y d a ha Z J c t hZ p hp h
  choose P hP hrep using fun k => extendFactor μ hspan (p k) (hp k)
  have hsel (r : ℝ) (f : F) (b : T) :
      IsTraceClass (Z r f b) ∧
      KPDiscreteWordSum z (kpDiscreteTraceWeight D (Z r f b)) (t (Z r f b)) ∧
      KPDiscreteWordFibre z (kpDiscreteTraceWeight D (Z r f b)) y i ∧
      ∀ k, kpDiscreteTraceWeight D (Z r f b) (i k) = if d k = r then a f k * P k b else 0 := by
    have ht := onSpan hspan (Z r f) (fun s => (h r f s).1)
    let q : I → T →ₗ[ℂ] ℂ := fun k => if d k = r then a f k • P k else 0
    have hq (k : I) (u : T) : q k u = if d k = r then a f k * P k u else 0 := by
      by_cases he : d k = r <;> simp [q, he]
    have he := propagate hspan z y i (linearWeight D (Z r f) ht)
      (fun l => linearWord (Z r f) ht (J l) (c l)) q (fun s => by
        obtain ⟨_,hs,hf,hw⟩ := h r f s
        refine ⟨hs,hf,fun k => ?_⟩
        rw [hq, hP]
        exact hw k) b
    refine ⟨ht b, he.1, he.2.1, fun k => ?_⟩
    exact (he.2.2 k).trans (hq k b)
  refine ⟨P, ?_, hrep, ?_⟩
  · intro k s
    obtain ⟨f,hf⟩ := ha k
    refine ⟨hP k s, mul_left_cancel₀ hf ?_⟩
    have hB := (hsel (d k) f (B s)).2.2.2 k
    rw [ite_eq_left rfl, hZ, (h (d k) f s).2.2.2 k, ite_eq_left rfl] at hB
    exact hB.symm
  · intro r f b
    obtain ⟨ht,hs,hf,hw⟩ := hsel r f b
    refine ⟨ht,hs,hf,hw,?_⟩
    have hsum : Summable (kpDiscreteTraceWeight D (Z r f b)) := by
      simpa [RankTwoMoments.word] using (hs.2 []).summable
    exact (hsum.comp_injective hf.1).congr hw

end Langlands.KazhdanPatterson
