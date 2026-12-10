import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup
import Langlands.Representation.Archimedean.GKModuleIndependentFamilyFinite

/-!
# Quotient by a largest proper submodule

Algebraic consequences of the existence of a largest proper submodule of a
Harish-Chandra module.
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace GKModule

variable (X : GKModule.{u, v, w} R)

/-- Take the quotient by a subspace stable under the compact and Lie actions. -/
abbrev quotient (W : GKStableSubspaces X.compactAction X.lieAction) : GKModule.{u, v, w} R where
  Space := X.Space ⧸ W.val
  compactAction := X.compactAction.quotient W.val (fun k _ hx => W.prop.1 k _ hx)
  lieAction := quotientLieAction X.lieAction W.val (fun Z _ hx => W.prop.2 Z _ hx)
  compatible := isGKModule_quotient R.harishChandraPair X.compatible W.val _ _

theorem isIntertwiner_mkQ (W : GKStableSubspaces X.compactAction X.lieAction) :
    X.IsIntertwiner (X.quotient W) W.val.mkQ :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

variable {X}

/-- The kernel of a compact and Lie intertwiner is a stable subspace. -/
def IsIntertwiner.stableKernel {Y : GKModule.{u, v, w'} R} {f : X.Space →ₗ[ℂ] Y.Space}
    (hf : X.IsIntertwiner Y f) : GKStableSubspaces X.compactAction X.lieAction :=
  ⟨LinearMap.ker f, ⟨fun k x hx => by
    rw [LinearMap.mem_ker, hf.1, LinearMap.mem_ker.mp hx, map_zero],
    fun Z x hx => by rw [LinearMap.mem_ker, hf.2, LinearMap.mem_ker.mp hx, map_zero]⟩⟩

theorem IsIntertwiner.stableKernel_lt_top {Y : GKModule.{u, v, w'} R}
    {f : X.Space →ₗ[ℂ] Y.Space} (hf : X.IsIntertwiner Y f) (hnz : f ≠ 0) :
    hf.stableKernel < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro heq
  apply hnz
  apply LinearMap.ker_eq_top.mp
  exact congrArg Subtype.val heq

/-- The quotient by a largest proper stable subspace is irreducible. -/
theorem isIrreducible_quotient_of_largest
    (W : GKStableSubspaces X.compactAction X.lieAction) (hW : W < ⊤)
    (hlargest : ∀ U : GKStableSubspaces X.compactAction X.lieAction, U < ⊤ → U ≤ W) :
    (X.quotient W).IsIrreducible := by
  let Y := X.quotient W
  let q : X.Space →ₗ[ℂ] Y.Space := W.val.mkQ
  have hq := X.isIntertwiner_mkQ W
  have hsurj := W.val.mkQ_surjective
  have hker : LinearMap.ker q = W.val := Submodule.ker_mkQ W.val
  refine ⟨?_, fun V hVK hVL => ?_⟩
  · have hproper : W.val ≠ ⊤ := fun heq => hW.ne (Subtype.ext heq)
    obtain ⟨x, hx⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hproper)
    have hqx : q x ≠ 0 := fun h => hx.2 (hker ▸ LinearMap.mem_ker.mpr h)
    exact ⟨⟨q x, 0, hqx⟩⟩
  · let U : GKStableSubspaces X.compactAction X.lieAction :=
      ⟨V.comap q, ⟨fun k x hx => by
        change q (X.compactAction k x) ∈ V
        rw [hq.1]
        exact hVK k (q x) hx, fun Z x hx => by
        change q (X.lieAction Z x) ∈ V
        rw [hq.2]
        exact hVL Z (q x) hx⟩⟩
    by_cases hU : U = ⊤
    · right
      apply eq_top_iff.mpr
      intro y _
      obtain ⟨x, rfl⟩ := hsurj y
      change x ∈ U.val
      rw [hU]
      exact Submodule.mem_top
    · left
      apply eq_bot_iff.mpr
      intro y hy
      obtain ⟨x, rfl⟩ := hsurj y
      have hx : x ∈ U.val := hy
      have hxW : x ∈ W.val := hlargest U (lt_top_iff_ne_top.mpr hU) hx
      rw [Submodule.mem_bot]
      exact LinearMap.mem_ker.mp (hker.symm ▸ hxW)

/-- Every surjective intertwiner to an irreducible module has the same kernel
when the source has a largest proper submodule. -/
theorem ker_eq_largest_of_surjective {Z : GKModule.{u, v, w'} R}
    (W : GKStableSubspaces X.compactAction X.lieAction) (hW : W < ⊤)
    (hlargest : ∀ U : GKStableSubspaces X.compactAction X.lieAction, U < ⊤ → U ≤ W)
    {f : X.Space →ₗ[ℂ] Z.Space} (hf : X.IsIntertwiner Z f) (hsurj : Function.Surjective f)
    (hirr : Z.IsIrreducible) : LinearMap.ker f = W.val := by
  let : Nontrivial Z.Space := hirr.1
  have hnz : f ≠ 0 := by
    intro hf0
    obtain ⟨z, hz⟩ := exists_ne (0 : Z.Space)
    obtain ⟨x, rfl⟩ := hsurj z
    exact hz (hf0 ▸ LinearMap.zero_apply x)
  have hle : LinearMap.ker f ≤ W.val := hlargest hf.stableKernel (hf.stableKernel_lt_top hnz)
  have hK : ∀ (k : R.maximalCompact), ∀ z ∈ W.val.map f, Z.compactAction k z ∈ W.val.map f := by
    rintro k _ ⟨x, hx, rfl⟩
    exact ⟨X.compactAction k x, W.prop.1 k x hx, hf.1 k x⟩
  have hL : ∀ (A : R.complexLieAlgebra), ∀ z ∈ W.val.map f, Z.lieAction A z ∈ W.val.map f := by
    rintro A _ ⟨x, hx, rfl⟩
    exact ⟨X.lieAction A x, W.prop.2 A x hx, hf.2 A x⟩
  rcases hirr.2 (W.val.map f) hK hL with himage | himage
  · refine le_antisymm hle fun x hx => ?_
    have hfx : f x ∈ W.val.map f := Submodule.mem_map_of_mem hx
    rwa [himage, Submodule.mem_bot, ← LinearMap.mem_ker] at hfx
  · exfalso
    apply hW.ne
    apply Subtype.ext
    apply eq_top_iff.mpr
    intro x _
    have hx : f x ∈ W.val.map f := himage ▸ Submodule.mem_top
    obtain ⟨y, hy, heq⟩ := hx
    have hdiff : x - y ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_sub, heq, sub_self]
    exact (sub_add_cancel x y) ▸ W.val.add_mem (hle hdiff) hy

/-- A surjective intertwiner with the prescribed kernel induces an equivalence
with the quotient by that kernel. -/
theorem isEquivalent_quotient_of_ker_eq {Z : GKModule.{u, v, w'} R}
    (W : GKStableSubspaces X.compactAction X.lieAction)
    {f : X.Space →ₗ[ℂ] Z.Space} (hf : X.IsIntertwiner Z f) (hsurj : Function.Surjective f)
    (hker : LinearMap.ker f = W.val) : Z.IsEquivalent (X.quotient W) := by
  let e : (X.quotient W).Space ≃ₗ[ℂ] Z.Space :=
    (Submodule.quotEquivOfEq W.val (LinearMap.ker f) hker.symm).trans
      (f.quotKerEquivOfSurjective hsurj)
  have he (x : X.Space) : e.symm (f x) = W.val.mkQ x := by
    apply e.injective
    rw [e.apply_symm_apply]
    rfl
  have hq := X.isIntertwiner_mkQ W
  refine ⟨e.symm, ⟨fun k z => ?_, fun A z => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := hsurj z
    change e.symm (Z.compactAction k (f x)) = (X.quotient W).compactAction k (e.symm (f x))
    rw [← hf.1, he, he]
    exact hq.1 k x
  · obtain ⟨x, rfl⟩ := hsurj z
    change e.symm (Z.lieAction A (f x)) = (X.quotient W).lieAction A (e.symm (f x))
    rw [← hf.2, he, he]
    exact hq.2 A x

end GKModule

end Langlands.RealReductive
