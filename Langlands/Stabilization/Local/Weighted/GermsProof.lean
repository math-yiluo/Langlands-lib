import Langlands.Stabilization.Local.Weighted.GermsStatement
import Langlands.Endoscopy.Weighted.OrbitalGermProof
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Local duality and the ordinary Shalika germ -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted

universe u v w

variable (A : Tests.{u,v}) {Y : Type*} [TopologicalSpace Y] (p : A.Index → Y) (C : Set Y)

theorem supportedOn_mono : Monotone (supportedOn A p) := by
  intro U V h
  refine iSup_le fun c => ?_
  exact le_iSup (fun c : V => geometricAt A (classFilter p c.val)) ⟨c.val, h c.property⟩

theorem mem_nearClasses (S : Set (Dist A)) : S ∈ nearClasses A p C ↔
    ∃ U ∈ 𝓝ˢ C, (supportedOn A p U : Set (Dist A)) ⊆ S :=
  mem_lift'_sets (fun _ _ h => supportedOn_mono A p h)

theorem geometricAt_regularNear (hC : C.Finite) :
    geometricAt A (regularNear A p C) = supportedOn A p C := by
  let : Finite C := hC.to_subtype
  have hl : 𝓝ˢ C = ⨆ c : C, 𝓝 c.val := by
    ext U
    simp only [mem_nhdsSet_iff_forall, Filter.mem_iSup, Subtype.forall]
  have hv : vanishing A (regularNear A p C) = ⨅ c : C, vanishing A (classFilter p c.val) := by
    ext f
    rw [Submodule.mem_iInf]
    change (∀ᶠ i in comap p (𝓝ˢ C), A.eval i f = 0) ↔
      ∀ c : C, ∀ᶠ i in comap p (𝓝 c.val), A.eval i f = 0
    rw [hl, comap_iSup, eventually_iSup]
  unfold geometricAt
  rw [hv, Subspace.dualAnnihilator_iInf_eq]
  rfl

theorem eventually_zero_of_vanishing {f : A.Q} (hf : f ∈ vanishing A (regularNear A p C)) :
    ∀ᶠ δ in nearClasses A p C, δ f = 0 := by
  obtain ⟨U, hU, hu⟩ := Filter.mem_comap.mp hf
  obtain ⟨W, ho, hc, hw⟩ := mem_nhdsSet_iff_exists.mp hU
  have hle : supportedOn A p W ≤ LinearMap.ker (Module.Dual.eval ℂ A.Q f) := by
    refine iSup_le fun c δ hδ => ?_
    apply (Submodule.mem_dualAnnihilator δ).mp hδ f
    exact Filter.mem_comap.mpr ⟨W, ho.mem_nhds c.property, fun _ h => hu (hw h)⟩
  exact (mem_nearClasses A p C _).mpr ⟨W, ho.mem_nhdsSet.mpr hc, fun _ h => hle h⟩

theorem shalikaProjection_represents :
    ShalikaRepresentative A p C (shalikaProjection A p C) := by
  let K := vanishing A (regularNear A p C)
  let s := (K.mkQ.exists_rightInverse_of_surjective K.range_mkQ).choose
  have hs : K.mkQ.comp s = LinearMap.id :=
    (K.mkQ.exists_rightInverse_of_surjective K.range_mkQ).choose_spec
  change ShalikaRepresentative A p C (s.comp K.mkQ).dualMap
  constructor
  · rintro _ ⟨δ, rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro f hf
    have hz : K.mkQ f = 0 := (Submodule.Quotient.mk_eq_zero K).mpr hf
    rw [LinearMap.dualMap_apply, LinearMap.comp_apply, hz, map_zero, map_zero]
  · intro f
    have hd : s (K.mkQ f) - f ∈ K :=
      (Submodule.Quotient.eq K).mp (LinearMap.congr_fun hs (K.mkQ f))
    filter_upwards [eventually_zero_of_vanishing A p C hd] with δ hδ
    rw [map_sub] at hδ
    exact sub_eq_zero.mp hδ

theorem regularSpan_supportedOn (U : Set Y) :
    regularSpan A (p ⁻¹' U) ≤ supportedOn A p U := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  apply (le_iSup (fun c : U => geometricAt A (classFilter p c.val)) ⟨p i, hi⟩ :
    geometricAt A (classFilter p (p i)) ≤ supportedOn A p U)
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro f hf
  obtain ⟨W, hW, hw⟩ := Filter.mem_comap.mp hf
  have hiW : p i ∈ W := mem_of_mem_nhds hW
  exact hw (show i ∈ p ⁻¹' W from hiW)

theorem regular_tendsto_nearClasses :
    Tendsto A.eval (regularNear A p C) (nearClasses A p C) := by
  intro S hS
  obtain ⟨U, hU, hu⟩ := (mem_nearClasses A p C S).mp hS
  apply Filter.mem_map.mpr
  refine Filter.mem_comap.mpr ⟨U, hU, fun i hi => hu ?_⟩
  exact regularSpan_supportedOn A p U (Submodule.subset_span (Set.mem_image_of_mem _ hi))

variable {A p C}

theorem ShalikaRepresentative.isGerm {g : Dist A →ₗ[ℂ] Dist A}
    (hg : ShalikaRepresentative A p C g) : IsGerm A (regularNear A p C) g :=
  ⟨hg.1, fun f => (regular_tendsto_nearClasses A p C).eventually (hg.2 f)⟩

theorem ShalikaRepresentative.germ_eq [FiniteDimensional ℂ (LocalTests A (regularNear A p C))]
    {g g' : Dist A →ₗ[ℂ] Dist A} (hg : ShalikaRepresentative A p C g)
    (hg' : ShalikaRepresentative A p C g') : germOf A p C g = germOf A p C g' := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  have h : ∀ᶠ δ in nearClasses A p C, δ ∈ Set.univ → g δ = g' δ := by
    refine eventually_eq_of_geometricAt (L := regularNear A p C) (d := g) (d' := g')
      (fun δ => hg.1 ⟨δ, rfl⟩) (fun δ => hg'.1 ⟨δ, rfl⟩) ?_
    intro f
    filter_upwards [hg.2 f, hg'.2 f] with δ hd hd' _
    exact hd.trans hd'.symm
  exact h.mono fun δ hδ => hδ (Set.mem_univ δ)

/-- Ordinary germs on a finite union of classes and separation by regular distributions. -/
theorem ordinaryShalikaLaws : OrdinaryShalikaLaws.{u, v, w} := by
  intro A Y _ p C hC L N
  have hl := geometricAt_regularNear A p C hC
  have hr := shalikaProjection_represents A p C
  refine ⟨hl, mem_nearClasses A p C, hr, ?_⟩
  intro hfin
  constructor
  · intro G
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact hg.germ_eq hr
    · rintro rfl
      exact ⟨_, hr, rfl⟩
  · intro g hg
    refine ⟨hg.isGerm, ?_⟩
    intro V hV S hS U hU τ hτ
    obtain ⟨W, hW, hw⟩ := (mem_nearClasses A p C S).mp hS
    have hU' : U ∩ p ⁻¹' W ∈ L := inter_mem hU (preimage_mem_comap hW)
    rw [← hl] at hτ
    obtain ⟨γ, hγ, he⟩ := (regularLift A L).2 g hg.isGerm V hV _ hU' τ hτ
    have hle {D : Set A.Index} (hd : (U ∩ p ⁻¹' W) ∩ V ⊆ D) : γ ∈ regularSpan A D :=
      Submodule.span_mono (Set.image_mono hd) hγ
    exact ⟨γ, hle (fun _ h => ⟨h.1.1, h.2⟩),
      hw (regularSpan_supportedOn A p W (hle fun _ h => h.1.2)), he⟩

end Langlands.Stabilization.Local.Weighted
