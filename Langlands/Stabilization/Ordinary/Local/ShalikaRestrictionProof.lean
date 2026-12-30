import Langlands.Stabilization.Ordinary.Local.ShalikaRestriction
import Langlands.Stabilization.Ordinary.Local.ProperLeviGermsProof

/-! # A common neighborhood of agreement for ordinary and stable rows -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false
universe u v w

namespace Langlands.Stabilization.Ordinary.Local

section
variable {A : Tests.{u,v}} {Y : Type w} [TopologicalSpace Y] {p : A.Index → Y}

private theorem support_mono (A : Tests.{u,v}) (p : A.Index → Y) :
    Monotone (fun U => (supportedOn A p U : Set (Dist A))) := by
  intro U V huv
  suffices supportedOn A p U ≤ supportedOn A p V from this
  exact iSup_le fun c => le_iSup (fun z : V => geometricAt A (classFilter p z.val))
    ⟨c.val, huv c.property⟩

private theorem eval_supported {U : Set Y} {i : A.Index} (hi : p i ∈ U) :
    A.eval i ∈ supportedOn A p U := by
  apply Submodule.mem_iSup_of_mem (p := fun c : U => geometricAt A (classFilter p c.val))
    ⟨p i, hi⟩
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro f hf
  obtain ⟨V, hV, hsub⟩ := mem_comap.mp
    (show {j | A.eval j f = 0} ∈ classFilter p (p i) from hf)
  have hv : p i ∈ V := mem_of_mem_nhds hV
  exact hsub (show i ∈ p ⁻¹' V from hv)

end

theorem shalikaRestriction : ShalikaRestrictionStatement.{u,v,w} := by
  intro A Y _ p C D hDC _ g h hg hh L
  let W := geometricAt A (regularNear A p C)
  have hw : FiniteDimensional ℂ W :=
    (Submodule.finite_dualAnnihilator_iff (W := vanishing A (regularNear A p C))).mpr inferInstance
  have hs : L ≤ W := by
    apply Submodule.dualAnnihilator_anti
    intro f hf
    exact (show ∀ᶠ i in regularNear A p C, A.eval i f = 0 from hf).filter_mono
      (comap_mono (nhdsSet_mono hDC))
  have hl : FiniteDimensional ℂ L := Submodule.finiteDimensional_of_le hs
  have hm := support_mono A p
  have hn : nearClasses A p D ≤ nearClasses A p C := by
    intro S hS
    obtain ⟨U, hu, he⟩ := (mem_lift'_sets hm).mp hS
    exact (mem_lift'_sets hm).mpr ⟨U, nhdsSet_mono hDC hu, he⟩
  let d : Dist A → W := fun δ => ⟨g δ - h δ, W.sub_mem (hg.1 ⟨δ, rfl⟩) (hs (hh.1 ⟨δ, rfl⟩))⟩
  have heq : (g : Dist A → Dist A) =ᶠ[nearClasses A p D] h := by
    have hz : ∀ᶠ δ in nearClasses A p D, (d δ).val ∈ (⊤ : Submodule ℂ A.Q).dualAnnihilator := by
      apply Germs.uniformGermAnnihilation A W ⊤ _ _ d
      intro f _
      filter_upwards [(hg.2 f).filter_mono hn, hh.2 f] with δ h₁ h₂
      exact sub_eq_zero.mpr (h₁.trans h₂.symm)
    filter_upwards [hz] with δ hδ
    exact LinearMap.ext fun f => sub_eq_zero.mp ((Submodule.mem_dualAnnihilator _).mp hδ f trivial)
  refine ⟨(Submodule.finite_dualAnnihilator_iff (W := vanishing A (regularNear A p D))).mp hl,
    ?_, heq, ?_⟩
  · intro δ hδ
    apply LinearMap.ext
    intro f
    obtain ⟨U, hU, hu⟩ := (mem_lift'_sets hm).mp ((hg.2 f).filter_mono hn)
    exact hu (hm (subset_of_mem_nhdsSet hU) hδ)
  intro s hcut
  let b : Dist A → W := fun δ => ⟨g δ, hg.1 ⟨δ, rfl⟩⟩
  have hst : ∀ᶠ δ in nearClasses A p D, δ ∈ stableDual A s → g δ ∈ stableDual A s := by
    apply eventually_inf_principal.mp
    apply Germs.uniformGermAnnihilation A W (stableKernel A s) _ _ b
    intro f hf
    apply eventually_inf_principal.mpr
    filter_upwards [(hg.2 f).filter_mono hn] with δ he hδ
    exact he.trans ((Submodule.mem_dualAnnihilator _).mp hδ f hf)
  obtain ⟨V, hV, hv⟩ := (mem_lift'_sets hm).mp (heq.and hst)
  obtain ⟨U, hU, hsub, hrow, _⟩ := hcut V hV
  have ha (δ) (hδ : δ ∈ supportedOn A p U) : g δ = h δ ∧ g δ ∈ L ∧
      (δ ∈ stableDual A s → g δ ∈ stableDual A s) := by
    obtain ⟨he, hs'⟩ := hv (hm hsub hδ)
    exact ⟨he, he.symm ▸ (show h δ ∈ L from hh.1 ⟨δ, rfl⟩), hs'⟩
  refine ⟨U, hU, ha, ?_⟩
  intro i hi
  have hr : stableRow A s i ∈ supportedOn A p U := by
    change (∑ j ∈ (s i).support, s i j • A.eval j) ∈ supportedOn A p U
    exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (eval_supported ((hrow i j hj).mpr hi))
  have hb := ha _ hr
  exact ⟨(ha _ (eval_supported hi)).1, hb.1, hb.2.1, hb.2.2
    ((Submodule.mem_dualAnnihilator _).mpr fun _ hf => (Submodule.mem_iInf _).mp hf i)⟩

end Langlands.Stabilization.Ordinary.Local
