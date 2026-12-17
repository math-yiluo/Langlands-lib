import Langlands.GroupScheme.FixedWeil.Differential
import Langlands.Ngo.Local.LieDefect
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! # Weyl invariant tensors and equivariant character differentials -/

noncomputable section

universe u v z

open scoped TensorProduct
open Langlands.Representation Langlands.GroupScheme

namespace Langlands.Ngo.Local

variable (K : Type u) [Field K] (R B : Type u) [CommRing R] [CommRing B]
  [Algebra K R] [Algebra K B] [Algebra R B] [IsScalarTower K R B]
  (X : Type u) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

private def characterEquiv : B ⊗[K] toralLie K X ≃ₗ[K] (X →+ B) :=
  (TensorProduct.comm K B (toralLie K X)).trans <|
    (dualTensorHomEquiv K (K ⊗[ℤ] X) B).trans <|
      (LinearMap.liftBaseChangeEquiv K).symm.trans (addMonoidHomLequivInt K).symm

private theorem characterEquiv_tmul (b : B) (l : toralLie K X) (x : X) :
    characterEquiv K B X (b ⊗ₜ[K] l) x = l (1 ⊗ₜ[ℤ] x) • b := rfl

/-- Evaluation on characters, linear over the ring acting on the cover. -/
def tensorCharacters : B ⊗[K] toralLie K X ≃ₗ[R] (X →+ B) where
  toFun := characterEquiv K B X
  invFun := (characterEquiv K B X).symm
  left_inv := (characterEquiv K B X).left_inv
  right_inv := (characterEquiv K B X).right_inv
  map_add' := map_add _
  map_smul' r y := by
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => simp only [smul_add, map_add, ha, hb]
    | tmul b l =>
      apply AddMonoidHom.ext
      intro x
      change characterEquiv K B X ((r • b) ⊗ₜ[K] l) x =
        r • characterEquiv K B X (b ⊗ₜ[K] l) x
      rw [characterEquiv_tmul, characterEquiv_tmul, smul_comm]

theorem tensorCharacters_tmul (b : B) (l : toralLie K X) (x : X) :
    tensorCharacters K R B X (b ⊗ₜ[K] l) x = l (1 ⊗ₜ[ℤ] x) • b := rfl

variable {R B X} {ι : Type v} {Y : Type z} [AddCommGroup Y] (P : RootDatum ι X Y)
  (ρ : P.weylGroup →* (B →ₐ[R] B))

theorem tensorCharacters_action (w : P.weylGroup) (y : B ⊗[K] toralLie K X) (x : X) :
    tensorCharacters K R B X
      (diagonal (coverRepresentation ρ) (toralLieRepresentation K P) w y) (characterAction P w x)
      = ρ w (tensorCharacters K R B X y x) := by
  induction y using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, AddMonoidHom.add_apply, ha, hb]
  | tmul b l =>
    change tensorCharacters K R B X (ρ w b ⊗ₜ[K] lieAction K P w l) (w • x) = _
    rw [tensorCharacters_tmul, tensorCharacters_tmul, lieAction_apply, inv_smul_smul]
    exact (map_smul ((ρ w).restrictScalars K) _ _).symm

theorem tensorCharacters_mem_iff (y : B ⊗[K] toralLie K X) :
    tensorCharacters K R B X y ∈ FixedWeil.tangent ρ (characterAction P) ↔
      y ∈ (diagonal (coverRepresentation ρ) (toralLieRepresentation K P)).invariants := by
  constructor
  · intro h w
    apply (tensorCharacters K R B X).injective
    apply AddMonoidHom.ext
    intro z
    obtain ⟨x, rfl⟩ := (characterAction P w).surjective z
    exact (tensorCharacters_action K P ρ w y x).trans (h w x).symm
  · intro h w x
    have e := tensorCharacters_action K P ρ w y x
    rw [h w] at e
    exact e

/-- Invariants for the diagonal action correspond to equivariant additive functions. -/
def tangentTensors :
    (diagonal (coverRepresentation ρ) (toralLieRepresentation K P)).invariants ≃ₗ[R]
      FixedWeil.tangent ρ (characterAction P) :=
  (tensorCharacters K R B X).ofSubmodules _ _ (by
    ext y
    obtain ⟨z, rfl⟩ := (tensorCharacters K R B X).surjective y
    rw [Submodule.mem_map_equiv]
    simp only [LinearEquiv.symm_apply_apply, tensorCharacters_mem_iff])

variable {C : Type u} [CommRing C] [Algebra K C] [Algebra R C] [IsScalarTower K R C]
  (σ : P.weylGroup →* (C →ₐ[R] C)) (f : B →ₐ[R] C)

theorem tensorCharacters_map (y : B ⊗[K] toralLie K X) (x : X) :
    tensorCharacters K R C X (TensorProduct.AlgebraTensorModule.map f.toLinearMap
      (LinearMap.id (R := K) (M := toralLie K X)) y) x = f (tensorCharacters K R B X y x) := by
  induction y using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, AddMonoidHom.add_apply, ha, hb]
  | tmul b l =>
    change tensorCharacters K R C X (f b ⊗ₜ[K] l) x = _
    rw [tensorCharacters_tmul, tensorCharacters_tmul]
    exact (map_smul (f.restrictScalars K) _ _).symm

theorem tangentTensors_map (hf : ∀ w b, f (ρ w b) = σ w (f b))
    (y : (diagonal (coverRepresentation ρ) (toralLieRepresentation K P)).invariants) (x : X) :
    (tangentTensors K P σ
      (onFixedTensor (coverRepresentation ρ) (coverRepresentation σ) f.toLinearMap
        (toralLieRepresentation K P) hf y)).val x = f ((tangentTensors K P ρ y).val x) :=
  tensorCharacters_map K f y.val x

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

variable {G H : GroupScheme (Spec (CommRingCat.of R))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

local instance kernelComm : CommGroup (lieKernel G R) := lieKernelCommGroup _
local instance kernelModule : Module R (Additive (lieKernel G R)) := lieKernelModule _

variable (j : G.affinePointFunctor ⟶ FixedWeil.pointFunctor ρ (characterAction P))
  (hj : FixedWeil.TangentComparison j)

/-- The Lie algebra of the group as an invariant tensor module. -/
def lieTensors : Additive (lieKernel G R) ≃ₗ[R]
    (diagonal (coverRepresentation ρ) (toralLieRepresentation K P)).invariants :=
  (FixedWeil.differentialEquiv j hj).trans (tangentTensors K P ρ).symm

variable (i : H.affinePointFunctor ⟶ FixedWeil.pointFunctor σ (characterAction P))
  (hi : FixedWeil.TangentComparison i)
  (g : G ⟶ H) (hf : ∀ w b, σ w (f b) = f (ρ w b))
  (hg : ∀ p : Lie.AffinePoints G (DualNumber R),
    i.app (FixedWeil.dualTest R) (p ≫ g.hom.hom) =
      FixedWeil.coverMapHom ρ σ (characterAction P) f hf (FixedWeil.dualTest R)
        (j.app (FixedWeil.dualTest R) p))

include hg in
theorem lieTensors_map (p : Additive (lieKernel G R)) :
    lieTensors K P σ i hi (Lie.targetMapLinear g R p) =
      onFixedTensor (coverRepresentation ρ) (coverRepresentation σ) f.toLinearMap
        (toralLieRepresentation K P) (fun w b => (hf w b).symm) (lieTensors K P ρ j hj p) := by
  apply (tangentTensors K P σ).injective
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  rw [tangentTensors_map K P ρ σ f (fun w b => (hf w b).symm)]
  unfold lieTensors
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  exact FixedWeil.differential_naturality j i g f hf hg p x

private def cokernelEquiv {M N U V : Type*} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup U] [AddCommGroup V] [Module R M] [Module R N] [Module R U] [Module R V]
    (l : M →ₗ[R] N) (r : U →ₗ[R] V) (e : M ≃ₗ[R] U) (d : N ≃ₗ[R] V)
    (h : ∀ p, d (l p) = r (e p)) :
    (N ⧸ LinearMap.range l) ≃ₗ[R] (V ⧸ LinearMap.range r) :=
  Submodule.Quotient.equiv _ _ d (by
    have he : d.toLinearMap ∘ₗ l = r ∘ₗ e.toLinearMap := LinearMap.ext h
    rw [← LinearMap.range_comp, he, LinearEquiv.range_comp])

set_option maxHeartbeats 800000 in
/-- Passing to cokernels in the Lie comparison square. -/
def lieTensorCokernel :=
  let l := Lie.targetMapLinear g R
  let r := onFixedTensor (coverRepresentation ρ) (coverRepresentation σ) f.toLinearMap
    (toralLieRepresentation K P) (fun w b => (hf w b).symm)
  let e := lieTensors K P ρ j hj
  let d := lieTensors K P σ i hi
  cokernelEquiv
    (U := (diagonal (coverRepresentation ρ) (toralLieRepresentation K P)).invariants)
    (V := (diagonal (coverRepresentation σ) (toralLieRepresentation K P)).invariants)
    l r e d (lieTensors_map K P ρ σ f j hj i hi g hf hg)

end Langlands.Ngo.Local
