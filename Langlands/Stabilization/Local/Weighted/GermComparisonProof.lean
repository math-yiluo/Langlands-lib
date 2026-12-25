import Langlands.Stabilization.Local.Weighted.GermComparisonStatement
import Langlands.Stabilization.Local.Weighted.StableGermProof

/-! # Recovering comparison and stability at the center -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted

universe u v

variable {A B : Tests.{u,v}} {Y : Type*} [TopologicalSpace Y] {p : A.Index → Y}
  {C : Set Y} {D : Set (Dist A)} {u₀ : Dist A →ₗ[ℂ] Dist A}

theorem HasGermLifts.exists_of_eventually {H : Submodule ℂ (Dist A)}
    (hl : HasGermLifts A p C D H u₀) {τ : Dist A} (hτ : τ ∈ H)
    {R : Dist A → Prop} (hr : ∀ᶠ γ in nearIn A p C D, R γ) :
    ∃ γ ∈ D, u₀ γ = τ ∧ R γ := by
  obtain ⟨γ, hd, hs, he⟩ := hl _ (eventually_inf_principal.mp hr) τ hτ
  exact ⟨γ, hd, he, hs hd⟩

theorem regular_germ_lifts (hC : C.Finite)
    [FiniteDimensional ℂ (LocalTests A (regularNear A p C))]
    (hu : ShalikaRepresentative A p C u₀)
    {V : Set A.Index} (hV : Detects A (regularNear A p C) V) :
    HasGermLifts A p C (regularSpan A V) (supportedOn A p C) u₀ := by
  intro S hS τ hτ
  obtain ⟨γ, hm, hs, he⟩ :=
    (ordinaryShalikaLaws A Y p C hC).2.2.2.2 u₀ hu |>.2 V hV S hS Set.univ univ_mem τ hτ
  rw [Set.univ_inter] at hm
  exact ⟨γ, hm, hs, he⟩

theorem stable_regular_germ_lifts [TopologicalSpace A.Index]
    (s : A.Index → A.Index →₀ ℂ) (hC : C.Finite) (hp : Continuous p)
    (hc : ∀ f : A.Q, Continuous fun i => stableRow A s i f)
    (hcut : StableCutoffs A s p C) [FiniteDimensional ℂ (LocalTests A (regularNear A p C))]
    (hu : ShalikaRepresentative A p C u₀)
    {V : Set A.Index} (ho : IsOpen V) (hV : Dense V)
    (hs : ∀ i ∈ V, ∀ j ∈ (s i).support, j ∈ V) :
    HasGermLifts A p C (stableSpan A s V) (supportedOn A p C ⊓ stableDual A s) u₀ := by
  intro S hS τ hτ
  obtain ⟨δ, hm, _, _, hn, he⟩ :=
    (stableGermLaws A s Y p C hC hp hc hcut u₀ hu).2 V ho hV hs S hS τ hτ
  exact ⟨δ, hm, hn, he⟩

/-- If functionals on the local test space eventually kill each element of a
fixed test subspace, they eventually kill the whole subspace. -/
theorem eventually_kills_subspace {L : Filter B.Index} [FiniteDimensional ℂ (LocalTests B L)]
    {F : Filter (Dist A)} {g : Dist A →ₗ[ℂ] Dist B}
    (hg : LinearMap.range g ≤ geometricAt B L) (K : Submodule ℂ B.Q)
    (hz : ∀ f ∈ K, ∀ᶠ γ in F, g γ f = 0) : ∀ᶠ γ in F, g γ ∈ K.dualAnnihilator := by
  let N := vanishing B L
  let X := K.map N.mkQ
  let b := Module.finBasis ℂ X
  choose f hf hq using fun i => Submodule.mem_map.mp (b i).property
  have hall : ∀ᶠ γ in F, ∀ i, g γ (f i) = 0 :=
    eventually_all.mpr fun i => hz (f i) (hf i)
  filter_upwards [hall] with γ hγ
  let φ := N.dualQuotEquivDualAnnihilator.symm ⟨g γ, hg ⟨γ, rfl⟩⟩
  have he : φ.comp X.subtype = 0 := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, Submodule.subtype_apply, ← hq i]
    exact hγ i
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro x hx
  exact LinearMap.congr_fun he ⟨N.mkQ x, x, hx, rfl⟩

theorem germComparisonLaws : GermComparisonLaws := by
  intro A B Y _ p C Z _ q U hC hU _ D u₀ hu F I P g hg
  have huC : ∀ γ, u₀ γ ∈ supportedOn A p C :=
    fun γ => (geometricAt_regularNear A p C hC).le (hu.1 ⟨γ, rfl⟩)
  have hmem : ∀ᶠ γ in F, γ ∈ D :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
  have hl := geometricAt_regularNear B q U hU
  constructor
  · intro I' P' g' hg' hm hlift hD atCenter
    have he : ∀ f : B.Q, ∀ᶠ γ in F,
        g γ f + I (u₀ γ) f = g' γ f + I' (u₀ γ) f := by
      intro f
      filter_upwards [hmem, hm, hg.2 f, hg'.2 f] with γ hγ hP h h'
      simp only [LinearMap.add_apply, LinearMap.comp_apply,
        hD γ hγ, hP, ← add_assoc] at h h'
      exact add_right_cancel (h.symm.trans h')
    have hiff : atCenter ↔ g =ᶠ[F] g' := by
      constructor
      · intro h
        have hh : ∀ᶠ γ in F, γ ∈ Set.univ → g γ = g' γ := by
          refine eventually_eq_of_geometricAt (L := regularNear B q U) (d := g) (d' := g')
            (fun γ => hl.ge (hg.1 ⟨γ, rfl⟩)) (fun γ => hl.ge (hg'.1 ⟨γ, rfl⟩)) ?_
          intro f
          filter_upwards [he f] with γ heq _
          rw [h _ (huC γ)] at heq
          exact add_right_cancel heq
        exact hh.mono fun γ hγ => hγ (Set.mem_univ γ)
      · intro h τ hτ
        apply LinearMap.ext
        intro f
        obtain ⟨γ, _, hγ, hgg, heq⟩ := hlift.exists_of_eventually hτ (h.and (he f))
        rw [hgg, hγ] at heq
        exact add_left_cancel heq
    refine ⟨hiff, fun h h' => hiff.mpr ?_⟩
    filter_upwards [h, h'] with γ hγ hγ'
    exact hγ.trans hγ'.symm
  · intro _ s t hs hP hlift hD atCenter
    have he : ∀ f ∈ stableKernel B t, ∀ᶠ δ in F, g δ f + I (u₀ δ) f = 0 := by
      intro f hf
      filter_upwards [hmem, hP, hg.2 f] with δ hδ hm h
      have hi := (Submodule.mem_dualAnnihilator _).mp (hD δ hδ) f hf
      have hz := (Submodule.mem_dualAnnihilator _).mp hm f hf
      simp only [LinearMap.add_apply, LinearMap.comp_apply, hi, hz, add_zero] at h
      exact h.symm
    have hiff : atCenter ↔ ∀ᶠ δ in F, g δ ∈ stableDual B t := by
      constructor
      · intro h
        apply eventually_kills_subspace (hg.1.trans hl.ge) (stableKernel B t)
        intro f hf
        have hst := (eventually_stable_germ A s p C hu).filter_mono
          (show F ≤ nearClasses A p C from inf_le_left)
        filter_upwards [he f hf, hmem, hst] with δ heq hδ hstable
        have huδ := h _ ⟨huC δ, hstable (hs hδ)⟩
        rw [(Submodule.mem_dualAnnihilator _).mp huδ f hf, add_zero] at heq
        exact heq
      · intro h τ hτ
        apply (Submodule.mem_dualAnnihilator _).mpr
        intro f hf
        obtain ⟨δ, _, hδ, hst, heq⟩ := hlift.exists_of_eventually hτ (h.and (he f hf))
        rw [hδ, (Submodule.mem_dualAnnihilator _).mp hst f hf, zero_add] at heq
        exact heq
    refine ⟨hiff, fun h => hiff.mpr ?_⟩
    filter_upwards [h] with δ hδ
    rw [hδ]
    exact Submodule.zero_mem _

end Langlands.Stabilization.Local.Weighted
