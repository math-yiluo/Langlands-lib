import Langlands.Stabilization.Ordinary.Local.StableTraceLift
import Langlands.Stabilization.Ordinary.Local.StableTraceGermsProof
import Langlands.Stabilization.Ordinary.Local.StableRegularLiftProof
import Langlands.Stabilization.Ordinary.Local.ProperLeviGermsProof

/-! # Compatible sections of the ordinary and stable germ maps -/

open CategoryTheory Filter Topology Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe s u

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

section Sections

variable {X : Type u} [AddCommGroup X] [Module ℂ X] {g : X →ₗ[ℂ] X}
  {R D : Submodule ℂ X}

private theorem section_of_map_eq (he : R.map g = D) :
    ∃ t : D →ₗ[ℂ] X, ∀ x, t x ∈ R ∧ g (t x) = x.val := by
  let q := (g.comp R.subtype).codRestrict D fun x => he ▸
    (show g x.val ∈ R.map g from ⟨x.val, x.property, rfl⟩)
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x, hx, hxy⟩ := show y.val ∈ R.map g from he.symm ▸ y.property
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  obtain ⟨t, ht⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  exact ⟨R.subtype.comp t, fun x => ⟨(t x).property, congrArg Subtype.val
    (LinearMap.congr_fun ht x)⟩⟩

private theorem section_with_subspace {P S : Submodule ℂ X}
    (hR : R.map g = D) (hp : P ≤ R) (he : P.map g = D ⊓ S) :
    ∃ σ : D →ₗ[ℂ] X, ∀ x, σ x ∈ R ∧ g (σ x) = x.val ∧ (x.val ∈ S → σ x ∈ P) := by
  obtain ⟨t, ht⟩ := section_of_map_eq hR
  obtain ⟨u, hu⟩ := section_of_map_eq he
  let M := D ⊓ S
  let i : M →ₗ[ℂ] D := Submodule.inclusion inf_le_left
  obtain ⟨p, hpi⟩ := i.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective inf_le_left))
  refine ⟨u.comp p + t.comp (LinearMap.id - i.comp p), fun x => ?_⟩
  change u (p x) + t (x - i (p x)) ∈ R ∧ g (u (p x) + t (x - i (p x))) = x.val ∧
    (x.val ∈ S → u (p x) + t (x - i (p x)) ∈ P)
  refine ⟨R.add_mem (hp (hu _).1) (ht _).1, ?_, ?_⟩
  · rw [map_add, (hu _).2, (ht _).2]
    rw [add_comm]
    exact sub_add_cancel _ _
  · intro hx
    have hfix : i (p x) = x := congrArg i (LinearMap.congr_fun hpi
      (⟨x.val, x.property, hx⟩ : M))
    rw [hfix, sub_self, map_zero, add_zero]
    exact (hu _).1

end Sections

variable {A : Tests.{0,0}} {L : Filter A.Index} {g : Dist A →ₗ[ℂ] Dist A}

private theorem span_agrees (U : Set A.Index) (f : A.Q)
    (h : ∀ i ∈ U, g (A.eval i) f = A.eval i f) :
    ∀ δ ∈ regularSpan A U, g δ f = δ f := by
  let e := Module.Dual.eval ℂ A.Q f
  intro δ hδ
  refine LinearMap.eqOn_span (f := e.comp g) (g := e) ?_ hδ
  rintro _ ⟨i, hi, rfl⟩
  exact h i hi

private theorem near_annihilator [FiniteDimensional ℂ (LocalTests A L)]
    (hg : IsGerm A L g) (K : Submodule ℂ A.Q) :
    ∃ U ∈ L, (regularSpan A U ⊓ K.dualAnnihilator).map g ≤ K.dualAnnihilator := by
  let P (U : Set A.Index) := (↑(regularSpan A U ⊓ K.dualAnnihilator) : Set (Dist A))
  have hp : Monotone P := by
    intro U V h δ hδ
    exact ⟨Submodule.span_mono (Set.image_mono h) hδ.1, hδ.2⟩
  have : FiniteDimensional ℂ (geometricAt A L) :=
    (Submodule.finite_dualAnnihilator_iff (W := vanishing A L)).mpr inferInstance
  let d := g.codRestrict (geometricAt A L) fun δ => hg.1 ⟨δ, rfl⟩
  have hz : ∀ f ∈ K, ∀ᶠ δ in L.lift' P, (d δ).val f = 0 := by
    intro f hf
    refine (eventually_lift'_iff hp).mpr ⟨_, hg.2 f, fun δ hδ => ?_⟩
    change g δ f = 0
    exact (span_agrees (A := A) (g := g) _ f (fun _ hi => hi) δ hδ.1).trans
      ((Submodule.mem_dualAnnihilator _).mp hδ.2 f hf)
  obtain ⟨U, hU, hu⟩ := (eventually_lift'_iff hp).mp
    (Germs.uniformGermAnnihilation A (geometricAt A L) K _ (L.lift' P) d hz)
  refine ⟨U, hU, ?_⟩
  rintro _ ⟨δ, hδ, rfl⟩
  exact hu δ hδ

/-- A single linear section near a trace fiber realizes stable distributions
by stable rows and detects stability. -/
theorem stableTraceLift : StableTraceLiftStatement.{s} := by
  intro F _ _ v H G j hj m hc hm D J n ρ hZ p R A B
  obtain ⟨T, ht, he, hdual⟩ := stableTraceGerms F v H G j hj m hc hm D J n ρ hZ
  refine ⟨T, ht, he, ?_⟩
  intro c L S hfd g hg U hU E
  have hp (i) := orbitalTraceParameter _ (H.C i) J (n i) (ρ i)
  have hcont (i) : Continuous (fun a : H.Reg i => p ⟨i, a⟩) :=
    (hp i).1.comp continuous_subtype_val
  have hdet : Detects A L R :=
    (leviOrbitalDetection F (Sum.inr v) H G j hj m hc hm _ p hcont c).1
  obtain ⟨U₀, hU₀, hpres⟩ := near_annihilator hg (LinearMap.ker T)
  have hE : ∀ᶠ i in L, ∀ f ∈ E, g (A.eval i) f = A.eval i f :=
    (eventually_all_finset _).mpr fun f _ => hg.2 f
  obtain ⟨V, hV, hsub, hrow, hmap⟩ :=
    (stableRegularLift F (Sum.inr v) H G j hj m hc hm D _ p hcont
      (fun i x y h => (hp i).2.1 x.val y.val h) c T ht).2 g hg _
        (inter_mem hU (inter_mem hU₀ hE))
  refine ⟨V, hV, fun _ hi => (hsub hi).1, ?_⟩
  let W := p ⁻¹' V ∩ R
  let P := (regularSpan B W).map T.dualMap
  have hPS : P ≤ S := LinearMap.map_le_range.trans
    (LinearMap.range_dualMap_eq_dualAnnihilator_ker T).le
  have hP : P.map g = geometricAt A L ⊓ S := hmap.trans (hdual c).2.symm
  have hR : (regularSpan A W).map g = geometricAt A L :=
    hg.map_regularSpan hdet (preimage_mem_comap hV)
  have hWS : (regularSpan A W ⊓ S).map g ≤ S := by
    have hw : W ⊆ U₀ := fun _ hi => (hsub hi.1).2.1
    exact (Submodule.map_mono (inf_le_inf
      (Submodule.span_mono (Set.image_mono hw)) le_rfl)).trans hpres
  constructor
  · apply le_antisymm (le_inf (LinearMap.map_le_range.trans hg.1) hWS)
    rw [← hP]
    exact Submodule.map_mono (le_inf hrow hPS)
  obtain ⟨σ, hσ⟩ := section_with_subspace hR hrow hP
  refine ⟨σ, fun δ => ?_⟩
  obtain ⟨hreg, hδ, hstable⟩ := hσ δ
  refine ⟨hreg, hδ, ?_, ⟨fun h => hPS (hstable h), ?_⟩, hstable⟩
  · intro f hf
    exact (span_agrees (g := g) W f (fun _ hi => (hsub hi.1).2.2 f hf) _ hreg).symm.trans
      (LinearMap.congr_fun hδ f)
  · intro h
    exact hWS ⟨σ δ, ⟨hreg, h⟩, hδ⟩

end Langlands.Stabilization.Ordinary.Local
