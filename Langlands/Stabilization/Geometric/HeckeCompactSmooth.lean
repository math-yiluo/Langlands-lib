import Langlands.Stabilization.Geometric.HeckeArchCoordinates

/-! # Smoothness of weighted compact averages on height domains -/

noncomputable section

open Langlands.Global Filter Topology MeasureTheory Set
open scoped ContDiff Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Stabilization.Geometric.GeometricTests

attribute [local instance] partTopology GlobalCentralTorus.domain_group

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {S : Finset (Place F)} {j : G.Indices S}

namespace ArchAverage

private def regular (x : Z.domain S j) (f : Z.domain S j → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (c : I → Z.domain S j → ℂ) (φ : (I → ℂ) → ℂ),
    (∀ i, ArchEntry (c i)) ∧ ContDiff ℝ ∞ φ ∧ ∀ᶠ y in 𝓝 x, f y = φ (fun i => c i y)

private theorem regular_add {x : Z.domain S j} {f g : Z.domain S j → ℂ}
    (hf : regular x f) (hg : regular x g) : regular x (fun y => f y + g y) := by
  obtain ⟨I,hI,c,φ,hc,hφ,hf⟩ := hf
  obtain ⟨J,hJ,d,ψ,hd,hψ,hg⟩ := hg
  refine ⟨I ⊕ J,inferInstance,Sum.elim c d,
    fun z => φ (fun i => z (.inl i)) + ψ (fun t => z (.inr t)),?_,?_,?_⟩
  · rintro (i | t)
    · exact hc i
    · exact hd t
  · have h₁ : ContDiff ℝ ∞ (fun z : I ⊕ J → ℂ => fun i : I => z (.inl i)) :=
      contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ : I ⊕ J => ℂ) (.inl i)
    have h₂ : ContDiff ℝ ∞ (fun z : I ⊕ J → ℂ => fun t : J => z (.inr t)) :=
      contDiff_pi.mpr fun t => contDiff_apply ℝ (fun _ : I ⊕ J => ℂ) (.inr t)
    exact (hφ.comp h₁).add (hψ.comp h₂)
  · filter_upwards [hf,hg] with y hy hz using congrArg₂ (· + ·) hy hz

variable {Y : Type v} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] {l r : Y → Z.domain S j} {b : Y → ℂ}
    {f : Z.Domain S → ℂ}

/-- Average two-sided translates on a single component. -/
def average (l r : Y → Z.domain S j) (b : Y → ℂ) (f : Z.Domain S → ℂ) (x : Z.domain S j) : ℂ :=
  ∫ y, b y * f ⟨j,l y * x * r y⟩ ∂ν

private theorem regular_local (hl : Continuous l) (hr : Continuous r) (hb : Continuous b)
    (hf : SmoothOnDomain Z S f) (x : Z.domain S j) (y : Y) :
    ∃ B ∈ 𝓝 y, MeasurableSet B ∧ ∀ E ⊆ B, MeasurableSet E →
      regular x (average (ν.restrict E) l r b f) := by
  obtain ⟨I,hI,c,φ,hc,hφ,h⟩ := hf j (l y * x * r y)
  have ht : Continuous (fun p : Y × Z.domain S j => l p.1 * p.2 * r p.1) :=
    ((hl.comp continuous_fst).mul continuous_snd).mul (hr.comp continuous_fst)
  obtain ⟨U,hU,W,hW,he⟩ := mem_nhds_prod_iff.mp ((ht.tendsto (y,x)).eventually h)
  obtain ⟨B,hB,hopen,hy⟩ := mem_nhds_iff.mp hU
  refine ⟨B,hopen.mem_nhds hy,hopen.measurableSet,fun E hE hm => ?_⟩
  obtain ⟨J,hJ,d,ψ,hd,hψ,hval⟩ := translate_chart (ν.restrict E) hl hr hb hc hφ
  refine ⟨J,hJ,d,ψ,hd,hψ,?_⟩
  filter_upwards [hW] with a ha
  rw [← hval]
  unfold average
  apply setIntegral_congr_fun hm
  intro z hz
  have eq := he (show (z,a) ∈ U ×ˢ W from ⟨hB (hE hz),ha⟩)
  change f ⟨j,l z * a * r z⟩ = φ (fun i => c i (l z * a * r z)) at eq
  exact congrArg (b z * ·) eq

private theorem regular_average (hl : Continuous l) (hr : Continuous r) (hb : Continuous b)
    (hf : SmoothOnDomain Z S f) (x : Z.domain S j) : regular x (average ν l r b f) := by
  let q := fun s : Set Y => ∃ t : Set Y, MeasurableSet t ∧ s ⊆ t ∧
    ∀ E ⊆ t, MeasurableSet E → regular x (average (ν.restrict E) l r b f)
  have cont : Continuous (fun z : Z.domain S j => f ⟨j,z⟩) :=
    continuous_iff_continuousAt.mpr (hf.continuousAt j)
  have hint (a : Z.domain S j) : Integrable (fun y => b y * f ⟨j,l y * a * r y⟩) ν :=
    (hb.mul (cont.comp ((hl.mul continuous_const).mul hr))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hq : q univ := by
    refine isCompact_univ.induction_on (p := q) ?_ ?_ ?_ ?_
    · refine ⟨∅,MeasurableSet.empty,Subset.rfl,fun E he _ => ?_⟩
      rw [subset_empty_iff.mp he]
      exact ⟨Empty,inferInstance,Empty.elim,fun _ => 0,fun i => i.elim,contDiff_const,
        Eventually.of_forall fun _ => by simp [average]⟩
    · rintro s t hst ⟨u,hu,htu,h⟩
      exact ⟨u,hu,hst.trans htu,h⟩
    · rintro s t ⟨u,hu,hs,h₁⟩ ⟨v,hv,ht,h₂⟩
      refine ⟨u ∪ v,hu.union hv,union_subset_union hs ht,fun E hE hm => ?_⟩
      have he : E \ u ⊆ v := fun y hy => (hE hy.1).resolve_left hy.2
      have H := regular_add (h₁ (E ∩ u) inter_subset_right (hm.inter hu))
        (h₂ (E \ u) he (hm.diff hu))
      have eq : average (ν.restrict E) l r b f = fun a =>
          average (ν.restrict (E ∩ u)) l r b f a + average (ν.restrict (E \ u)) l r b f a := by
        funext a
        unfold average
        have hd : Disjoint (E ∩ u) (E \ u) := disjoint_left.mpr fun _ hy hz => hz.2 hy.2
        rw [← setIntegral_union hd (hm.diff hu) (hint a).integrableOn (hint a).integrableOn,
          inter_union_sdiff]
      rw [eq]
      exact H
    · intro y _
      obtain ⟨B,hB,hm,hp⟩ := regular_local ν hl hr hb hf x y
      exact ⟨B,mem_nhdsWithin_of_mem_nhds hB,B,hm,Subset.rfl,hp⟩
  obtain ⟨t,_,ht,h⟩ := hq
  simpa only [Measure.restrict_univ] using h univ ht MeasurableSet.univ

theorem smooth_average (hl : Continuous l) (hr : Continuous r) (hb : Continuous b)
    (hf : SmoothOnDomain Z S f) (x : Z.domain S j) :
    ∃ (I : Type) (_ : Fintype I) (c : I → Z.domain S j → ℂ) (φ : (I → ℂ) → ℂ),
      (∀ i, ArchEntry (c i)) ∧ ContDiff ℝ ∞ φ ∧
      ∀ᶠ y in 𝓝 x, average ν l r b f y = φ (fun i => c i y) :=
  regular_average ν hl hr hb hf x

end ArchAverage
end Langlands.Stabilization.Geometric.GeometricTests
