import Langlands.Representation.RealReductive.ConnectedLimitPrimaryReduction
import Langlands.Representation.RealReductive.HarishChandraTranslationHilbertModel
import Langlands.Representation.RealReductive.TensorKTypeMultiplicityBound
import Langlands.Representation.RealReductive.CompactCartanHighestWeightExactness
import Langlands.Representation.RealReductive.CasimirMultiplierTrace
import Langlands.Representation.RealReductive.CasselmanNilradicalQuotientReductionProof

/-! # Equivalences and irreducible quotients of translations -/

noncomputable section

open Langlands.Archimedean
open Langlands.Representation (HasContinuousFiniteOrbits)
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.GKModule

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {X Y E F : GKModule.{u, v, w} R}

private theorem intertwines_congr {f : X.Space ≃ₗ[ℂ] Y.Space} {g : E.Space ≃ₗ[ℂ] F.Space}
    (hf : X.IsIntertwiner Y f.toLinearMap) (hg : E.IsIntertwiner F g.toLinearMap) :
    (X.tensor E).IsIntertwiner (Y.tensor F) (TensorProduct.congr f g).toLinearMap := by
  constructor
  · intro k z
    change TensorProduct.congr f g (tensorKRepresentation X.compactAction E.compactAction k z) =
      tensorKRepresentation Y.compactAction F.compactAction k (TensorProduct.congr f g z)
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [tensorKRepresentation_tmul, TensorProduct.congr_tmul]
      exact congrArg₂ (TensorProduct.tmul ℂ) (hf.1 k x) (hg.1 k y)
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  · intro Z z
    change TensorProduct.congr f g (tensorLieAction X.lieAction E.lieAction Z z) =
      tensorLieAction Y.lieAction F.lieAction Z (TensorProduct.congr f g z)
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [tensorLieAction_tmul, map_add, TensorProduct.congr_tmul]
      erw [show f (X.lieAction Z x) = _ from hf.2 Z x, show g (E.lieAction Z y) = _ from hg.2 Z y]
      rfl
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]

private theorem map_block {e : X.Space ≃ₗ[ℂ] Y.Space} (he : X.IsIntertwiner Y e.toLinearMap)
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

/-- The linear equivalence on translated modules induced by equivalences on both factors. -/
def translationCongr (χ : R.envelopingCenter → ℂ) (hR : R.IsInnerType)
    {f : X.Space ≃ₗ[ℂ] Y.Space} {g : E.Space ≃ₗ[ℂ] F.Space}
    (hf : X.IsIntertwiner Y f.toLinearMap) (hg : E.IsIntertwiner F g.toLinearMap) :
    (X.translation E χ hR).Space ≃ₗ[ℂ] (Y.translation F χ hR).Space :=
  (TensorProduct.congr f g).ofSubmodules _ _ (map_block (intertwines_congr hf hg) χ)

theorem IsEquivalent.translation (h : X.IsEquivalent Y) (h' : E.IsEquivalent F)
    (χ : R.envelopingCenter → ℂ) (hR : R.IsInnerType) :
    (X.translation E χ hR).IsEquivalent (Y.translation F χ hR) := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  have he := intertwines_congr hf hg
  exact ⟨translationCongr χ hR hf hg, fun k x => Subtype.ext (he.1 k x.val),
    fun Z x => Subtype.ext (he.2 Z x.val)⟩

theorem isEquivalent_translation_of_tensoringImage (X E Y : GKModule.{u, v, w} R)
    (χ : R.envelopingCenter → ℂ) (hR : R.IsInnerType)
    (h : IsTensoringImage Y.compactAction Y.lieAction X.compactAction X.lieAction
      E.compactAction E.lieAction χ) : Y.IsEquivalent (X.translation E χ hR) := by
  obtain ⟨i, hi, hK, hL, hr⟩ := h
  exact ⟨Y.tensoringImageEquiv X E χ hR i hi hr, fun k x => Subtype.ext (hK k x),
    fun Z x => Subtype.ext (hL Z x)⟩

/-- A quotient of Harish-Chandra modules splits for the compact action. -/
theorem exists_compactSection {f : X.Space →ₗ[ℂ] Y.Space}
    (hf : X.IsIntertwiner Y f) (hs : Function.Surjective f) :
    ∃ i : Y.Space →ₗ[ℂ] X.Space, Function.RightInverse i f ∧
      ∀ k y, i (Y.compactAction k y) = X.compactAction k (i y) := by
  let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  let : X.compactAction.IsSemisimpleRepresentation :=
    HasContinuousFiniteOrbits.isSemisimple ⟨X.compatible.1, X.compatible.2.1⟩
  let N : Subrepresentation X.compactAction :=
    ⟨LinearMap.ker f, fun k x hx => by
      rw [LinearMap.mem_ker, hf.1, LinearMap.mem_ker.mp hx, map_zero]⟩
  obtain ⟨C, hC⟩ := exists_isCompl N
  have hsup : LinearMap.ker f ⊔ C.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule hC.sup_eq_top
  have hinf : C.toSubmodule ⊓ LinearMap.ker f = ⊥ :=
    congrArg Subrepresentation.toSubmodule hC.symm.inf_eq_bot
  have hinj : Set.InjOn f C.toSubmodule :=
    LinearMap.disjoint_ker_iff_injOn.mp (disjoint_iff_inf_le.mpr hinf.le)
  have hb : Function.Bijective (f.domRestrict C.toSubmodule) := by
    refine ⟨fun x y h => Subtype.ext (hinj x.property y.property h), fun y => ?_⟩
    obtain ⟨z, hz⟩ := hs y
    have hz' : z ∈ LinearMap.ker f ⊔ C.toSubmodule := hsup ▸ Submodule.mem_top
    obtain ⟨n, hn, x, hx, rfl⟩ := Submodule.mem_sup.mp hz'
    exact ⟨⟨x, hx⟩, by change f x = y; simpa only [map_add, LinearMap.mem_ker.mp hn, zero_add] using hz⟩
  let e := LinearEquiv.ofBijective _ hb
  let i := C.toSubmodule.subtype.comp e.symm.toLinearMap
  have hi : Function.RightInverse i f := fun y => e.apply_symm_apply y
  refine ⟨i, hi, fun k y => hinj (e.symm _).property (C.apply_mem_toSubmodule k (e.symm y).property) ?_⟩
  change f (i (Y.compactAction k y)) = f (X.compactAction k (i y))
  rw [hi, hf.1, hi]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- A nonzero quotient of a generalized block on which the center acts by
scalars has the specified central character of that block. -/
theorem character_eq_of_block_quotient {χ ψ : R.envelopingCenter →ₐ[ℂ] ℂ}
    {hR : R.IsInnerType} {q : (X.generalizedCentralBlock χ hR).Space →ₗ[ℂ] Y.Space}
    (hq : (X.generalizedCentralBlock χ hR).IsIntertwiner Y q) (hs : Function.Surjective q)
    (hne : Nontrivial Y.Space) (hψ : HasSpecifiedInfinitesimalCharacter R Y.lieAction ψ) :
    ψ = χ := by
  obtain ⟨y, hy⟩ := exists_ne (0 : Y.Space)
  obtain ⟨x, rfl⟩ := hs y
  let T := X.generalizedCentralBlock χ hR
  let i : T.Space →ₗ[ℂ] X.Space := (generalizedEigenspace X.lieAction χ).subtype
  apply AlgHom.ext
  intro z
  let a := UniversalEnvelopingAlgebra.lift ℂ X.lieAction z.val - χ z • 1
  let b := UniversalEnvelopingAlgebra.lift ℂ T.lieAction z.val - χ z • 1
  have hi (v : T.Space) : i (b v) = a (i v) := by
    simp only [a, b, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul]
    rw [lift_apply_map_of_intertwines T.lieAction X.lieAction i (fun _ _ => rfl)]
  have hp (v : T.Space) : q (b v) = (ψ z - χ z) • q v := by
    simp only [b, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul]
    rw [lift_apply_map_of_intertwines _ _ q hq.2, hψ, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, Module.End.one_apply, sub_smul]
  have hm (n : ℕ) : i ((b ^ n) x) = (a ^ n) (i x) ∧
      q ((b ^ n) x) = (ψ z - χ z) ^ n • q x := by
    induction n with
    | zero => simp
    | succ n ih => simp only [pow_succ', Module.End.mul_apply, hi, hp, ih.1, ih.2, smul_smul, and_self]
  obtain ⟨n, hn⟩ := mem_generalizedEigenspace.mp x.property z
  have hz : (b ^ n) x = 0 := Subtype.ext ((hm n).1.trans hn)
  by_contra h
  exact smul_ne_zero (pow_ne_zero n (sub_ne_zero.mpr h)) hy
    ((hm n).2.symm.trans (by rw [hz, map_zero]))

end Langlands.RealReductive.GKModule
