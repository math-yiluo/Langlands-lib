import Langlands.Representation.RealReductive.ZuckermanSplitting
import Langlands.Representation.RealReductive.HarishChandraTranslationAdjunction

/-! # Generalized central blocks from central splittings -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.GKModule

open UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {X : GKModule.{u,v,w} R} {Y : GKModule.{u,v,w'} R}

private theorem map_generalizedCentralBlock {e : X.Space ≃ₗ[ℂ] Y.Space} (he : X.IsIntertwiner Y e.toLinearMap)
    (χ : R.envelopingCenter → ℂ) :
    (generalizedEigenspace X.lieAction χ).map e.toLinearMap =
      generalizedEigenspace Y.lieAction χ := by
  have hs : ∀ Z x, e.symm (Y.lieAction Z x) = X.lieAction Z (e.symm x) := by
    intro Z x
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    have h : e (X.lieAction Z (e.symm x)) = Y.lieAction Z (e (e.symm x)) := he.2 Z (e.symm x)
    rw [h, LinearEquiv.apply_symm_apply]
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact mapsTo_generalizedEigenspace_of_center_intertwines χ e.toLinearMap
      (fun z => lift_apply_map_of_intertwines _ _ _ he.2 z.val) hx
  · intro y hy
    exact ⟨e.symm y, mapsTo_generalizedEigenspace_of_center_intertwines χ e.symm.toLinearMap
      (fun z => lift_apply_map_of_intertwines _ _ _ hs z.val) hy, e.apply_symm_apply _⟩

/-- An equivalence on the ambient modules restricts to corresponding central blocks. -/
def generalizedCentralBlockCongr (χ : R.envelopingCenter → ℂ) (hI : R.IsInnerType)
    {e : X.Space ≃ₗ[ℂ] Y.Space} (he : X.IsIntertwiner Y e.toLinearMap) :
    (X.generalizedCentralBlock χ hI).Space ≃ₗ[ℂ] (Y.generalizedCentralBlock χ hI).Space :=
  e.ofSubmodules _ _ (map_generalizedCentralBlock he χ)

theorem IsEquivalent.generalizedCentralBlock (h : X.IsEquivalent Y)
    (χ : R.envelopingCenter → ℂ) (hI : R.IsInnerType) :
    (X.generalizedCentralBlock χ hI).IsEquivalent (Y.generalizedCentralBlock χ hI) := by
  obtain ⟨e, he⟩ := h
  exact ⟨generalizedCentralBlockCongr χ hI he, fun k x => Subtype.ext (he.1 k x.val),
    fun Z x => Subtype.ext (he.2 Z x.val)⟩

private theorem eq_zero_of_mem_block_of_projector_zero
    {χ : R.envelopingCenter →ₐ[ℂ] ℂ} {e : R.envelopingCenter} (he : χ e = 1)
    {x : X.Space} (hx : x ∈ generalizedEigenspace X.lieAction χ)
    (hz : lift ℂ X.lieAction e.val x = 0) : x = 0 := by
  obtain ⟨n, hn⟩ := mem_generalizedEigenspace.mp hx e
  rw [he, one_smul] at hn
  induction n with
  | zero => exact hn
  | succ n ih =>
    apply ih
    rw [pow_succ, Module.End.mul_apply, LinearMap.sub_apply, hz, zero_sub, Module.End.one_apply,
      map_neg, neg_eq_zero] at hn
    exact hn

/-- A central splitting onto a module with the specified scalar character
identifies the whole generalized block with that module. -/
theorem HasCentralSplitting.isEquivalent_generalizedCentralBlock
    {χ : R.envelopingCenter →ₐ[ℂ] ℂ} (h : X.HasCentralSplitting Y χ) (hI : R.IsInnerType)
    (hY : ∀ z : R.envelopingCenter, lift ℂ Y.lieAction z.val = χ z • 1) :
    (X.generalizedCentralBlock χ hI).IsEquivalent Y := by
  obtain ⟨p, s, e, he, hp, hs, hps, hsp⟩ := h
  let P := p.domRestrict (generalizedEigenspace X.lieAction χ)
  have hinj : Function.Injective P := by
    intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply eq_zero_of_mem_block_of_projector_zero (X := X) he
      ((generalizedEigenspace X.lieAction χ).sub_mem x.property y.property)
    rw [← hsp, map_sub, show p x.val = p y.val from hxy, sub_self, map_zero]
  have hsurj : Function.Surjective P := by
    intro y
    refine ⟨⟨s y, mem_generalizedEigenspace.mpr fun z => ⟨1, ?_⟩⟩, hps y⟩
    rw [pow_one, LinearMap.sub_apply, ← lift_apply_map_of_intertwines _ _ _ hs.2]
    erw [hY z]
    simp only [LinearMap.smul_apply, Module.End.one_apply, map_smul, sub_self]
  exact ⟨LinearEquiv.ofBijective P ⟨hinj, hsurj⟩, fun k x => hp.1 k x.val,
    fun Z x => hp.2 Z x.val⟩

end Langlands.RealReductive.GKModule
