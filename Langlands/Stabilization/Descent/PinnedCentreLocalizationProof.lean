import Langlands.Stabilization.Descent.PinnedCentreLocalization
import Langlands.Stabilization.Descent.CentreLocalizationProof

/-! # Comparison with the pinned dual maximal torus -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Coefficient Endoscopy Endoscopy.Nonstandard

/-- On a stable set of simple coroots, the character kernel has a permuted
basis. The full set gives the group case, any stable subset the Levi case. -/
theorem pinnedCentreLocalization : PinnedCentreLocalizationStatement := by
  intro F _ _ D s hs S hS hstable W _ n π B Z A p hp hsur hker
  have ho : IsOpen ((pinnedTorusAction D s).ker : Set Gal(AlgebraicClosure F/F)) := by
    refine Subgroup.isOpen_mono ?_ hs
    intro g hg
    change (s g⁻¹).val.coweightMap = 1
    rw [show s g⁻¹ = 1 from s.ker.inv_mem hg]
    rfl
  let v : S → D.Y := fun i => D.datum.coroot i
  have hv : LinearIndependent ℤ v := D.base.linearIndepOn_coroot.mono hS
  have he : Submodule.span ℤ (Set.range v) = LinearMap.ker p := by
    rw [hker]
    exact congrArg (Submodule.span ℤ) (Set.image_eq_range D.datum.coroot S).symm
  let b := (Module.Basis.span hv).map (LinearEquiv.ofEq _ _ he)
  have hb (i : S) : (b i : D.Y) = D.datum.coroot i := by
    unfold b
    rw [Module.Basis.map_apply]
    exact Module.Basis.coe_span_apply hv i
  have hperm (g) (i : S) : ∃ j, pinnedTorusAction D s g (b i) = (b j : D.Y) := by
    refine ⟨⟨(s g).val.indexEquiv i, hstable g i i.property⟩, ?_⟩
    rw [hb, hb]
    change (s g⁻¹).val.coweightMap (D.datum.coroot i) = D.datum.coroot ((s g).val.indexEquiv i)
    rw [map_inv]
    change (s g).val.coweightEquiv.symm (D.datum.coroot i) = _
    rw [LinearEquiv.symm_apply_eq, RootPairing.Equiv.coweightEquiv_apply,
      RootPairing.Hom.coroot_coweightMap_apply, Equiv.symm_apply_apply]
  obtain ⟨e, he'⟩ := centreLocalization (pinnedTorusAction D s) A.ρ ho A.smooth p hp hsur b hperm
  exact ⟨ho, Nat.card_congr e.toEquiv, e, he'⟩

end Langlands.Stabilization.Descent
