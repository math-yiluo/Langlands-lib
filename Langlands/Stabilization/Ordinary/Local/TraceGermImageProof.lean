import Langlands.Stabilization.Ordinary.Local.TraceGermImage
import Langlands.Stabilization.Ordinary.Local.TraceGermLiftsProof
import Langlands.Stabilization.Ordinary.Local.ProperLeviGermsProof

/-! # Exact transfer of eventual conditions to the supported dual -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false
universe s

namespace Langlands.Stabilization.Ordinary.Local

section Image

variable {A : Tests.{0,0}} {Y : Type s} [TopologicalSpace Y] {p : A.Index → Y} {C : Set Y}

private theorem image_of_lifts {g : Dist A →ₗ[ℂ] Dist A} {D X : Set (Dist A)}
    {L : Submodule ℂ (Dist A)} (hl : HasGermLifts A p C D L g) (hx : D ⊆ X)
    (hg : ∀ᶠ δ in nearIn A p C X, g δ ∈ L) :
    Filter.map g (nearIn A p C X) = 𝓟 (L : Set (Dist A)) := by
  refine le_antisymm (le_principal_iff.mpr ?_) ?_
  · exact mem_map.mpr hg
  refine principal_le_iff.mpr fun V hV τ hτ => ?_
  have hv : ∀ᶠ δ in nearClasses A p C, δ ∈ X → g δ ∈ V := mem_inf_principal.mp hV
  obtain ⟨δ, hd, he, rfl⟩ := hl _ hv τ hτ
  exact he (hx hd)

private theorem support_eq_local (A : Tests.{0,0}) (p : A.Index → Y) (C : Set Y)
    [FiniteDimensional ℂ (LocalTests A (regularNear A p C))] :
    geometricAt A (regularNear A p C) = supportedOn A p C := by
  let W := supportedOn A p C
  have hle : W ≤ geometricAt A (regularNear A p C) := by
    refine iSup_le fun c => Submodule.dualAnnihilator_anti ?_
    intro f hf
    obtain ⟨U, hU, hu⟩ := mem_comap.mp
      (show {i | A.eval i f = 0} ∈ regularNear A p C from hf)
    exact mem_comap.mpr ⟨U, mem_nhdsSet_iff_forall.mp hU _ c.property, hu⟩
  have : FiniteDimensional ℂ (geometricAt A (regularNear A p C)) :=
    (Submodule.finite_dualAnnihilator_iff (W := vanishing A (regularNear A p C))).mpr inferInstance
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hle
  have hk : W.dualCoannihilator ≤ vanishing A (regularNear A p C) := by
    intro f hf
    let V := (p '' {i | A.eval i f ≠ 0})ᶜ
    have hV : V ∈ 𝓝ˢ C := by
      apply mem_nhdsSet_iff_forall.mpr
      intro c hc
      have hv : f ∈ vanishing A (classFilter p c) := by
        refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ f).mp fun δ hδ => ?_
        apply (Submodule.mem_dualCoannihilator f).mp hf
        exact Submodule.mem_iSup_of_mem (p := fun z : C => geometricAt A (classFilter p z.val))
          ⟨c, hc⟩ hδ
      obtain ⟨U, hU, hu⟩ := mem_comap.mp
        (show {i | A.eval i f = 0} ∈ classFilter p c from hv)
      apply mem_of_superset hU
      rintro _ hx ⟨i, hi, rfl⟩
      exact hi (hu (show i ∈ p ⁻¹' U from hx))
    exact mem_comap.mpr ⟨V, hV, fun i hi => Classical.byContradiction fun hn =>
      hi ⟨i, hn, rfl⟩⟩
  exact le_antisymm ((Submodule.dualAnnihilator_anti hk).trans
    (Subspace.dualCoannihilator_dualAnnihilator_eq (W := W)).le) hle

private theorem eventually_stable [FiniteDimensional ℂ (LocalTests A (regularNear A p C))]
    {g : Dist A →ₗ[ℂ] Dist A}
    (hg : ShalikaRepresentative A p C g) {s : A.Index → A.Index →₀ ℂ}
    {X : Set (Dist A)} (hx : X ⊆ stableDual A s) :
    ∀ᶠ δ in nearIn A p C X, g δ ∈ stableDual A s := by
  let W := geometricAt A (regularNear A p C)
  have : FiniteDimensional ℂ W :=
    (Submodule.finite_dualAnnihilator_iff (W := vanishing A (regularNear A p C))).mpr inferInstance
  let d := g.codRestrict W fun δ => hg.1 ⟨δ, rfl⟩
  apply Germs.uniformGermAnnihilation A W (stableKernel A s) _ (nearIn A p C X) d
  intro f hf
  apply eventually_inf_principal.mpr
  filter_upwards [hg.2 f] with δ he hδ
  exact he.trans ((Submodule.mem_dualAnnihilator _).mp (hx hδ) f hf)

end Image

/-- The two regular support filters push forward to principal filters,
so that eventual membership is equivalent to membership on every target. -/
theorem traceGermImage : TraceGermImageStatement.{s} := by
  intro F _ _ v H G j hj m hc hm D J n ρ hZ p R A s C hC hfd L
  have hs : geometricAt A (regularNear A p C) = L := support_eq_local A p C
  refine ⟨hs, fun g hg => ?_⟩
  have hr (δ : Dist A) : g δ ∈ L := hs.le (hg.1 ⟨δ, rfl⟩)
  obtain ⟨ho, ht⟩ := ((traceGermLifts F v H G j hj m hc hm D J n ρ hZ).2 C hC).2 g hg
  constructor
  · exact fun X hx => image_of_lifts ho hx (Eventually.of_forall hr)
  · intro X hx hu
    apply image_of_lifts ht hx
    exact (eventually_stable (s := s) hg hu).mono fun δ hδ => ⟨hr δ, hδ⟩

end Langlands.Stabilization.Ordinary.Local
