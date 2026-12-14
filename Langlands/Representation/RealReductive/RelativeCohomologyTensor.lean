import Langlands.Representation.RealReductive.ZuckermanCohomology
import Langlands.Representation.RealReductive.TensoringFunctor

/-! # Tensor decompositions on relative Lie algebra cohomology -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L M N F ι : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup F] [Module ℂ F]
  {π : L →ₗ⁅ℂ⁆ Module.End ℂ M} {σ : L →ₗ⁅ℂ⁆ Module.End ℂ N}
  (s : LieSubalgebra ℂ L) (q : ℕ)
  (T : F →ₗ[ℂ] M →ₗ[ℂ] N) (hT : ∀ f X m, σ X (T f m) = T f (π X m))

local notation "H𝟙" => relativeLieAlgebraCohomology π s q
local notation "H𝟚" => relativeLieAlgebraCohomology σ s q

/-- A linear family of intertwiners induces a linear family of cohomology maps. -/
def onCohomologyFamily (hT : ∀ f X m, σ X (T f m) = T f (π X m)) : F →ₗ[ℂ] H𝟙 →ₗ[ℂ] H𝟚 where
  toFun f := onCohomology s q (T f) (hT f)
  map_add' f g := by
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := (relativeCoboundaries π s q).mkQ_surjective x
    rw [LinearMap.add_apply, onCohomology_mkQ, onCohomology_mkQ, onCohomology_mkQ, ← map_add]
    apply congrArg (relativeCoboundaries σ s q).mkQ
    apply cocycles_ext
    intro y
    change T (f + g) (z.val y) = T f (z.val y) + T g (z.val y)
    rw [map_add, LinearMap.add_apply]
  map_smul' c f := by
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := (relativeCoboundaries π s q).mkQ_surjective x
    rw [RingHom.id_apply, LinearMap.smul_apply, onCohomology_mkQ, onCohomology_mkQ, ← map_smul]
    apply congrArg (relativeCoboundaries σ s q).mkQ
    apply cocycles_ext
    intro y
    change T (c • f) (z.val y) = c • T f (z.val y)
    rw [map_smul, LinearMap.smul_apply]

/-- The tensor map on relative cohomology defined by a family of coefficient maps. -/
def onCohomologyTensor (hT : ∀ f X m, σ X (T f m) = T f (π X m)) : H𝟙 ⊗[ℂ] F →ₗ[ℂ] H𝟚 :=
  TensorProduct.lift (onCohomologyFamily s q T hT).flip

theorem onCohomologyTensor_tmul (x : H𝟙) (f : F) :
    onCohomologyTensor s q T hT (x ⊗ₜ[ℂ] f) = onCohomology s q (T f) (hT f) x := rfl

variable [Fintype ι] (b : Module.Basis ι ℂ F) (S : ι → N →ₗ[ℂ] M)
  (hS : ∀ i X n, π X (S i n) = S i (σ X n))
  (hst : ∀ i f m, S i (T f m) = b.repr f i • m)
  (hts : ∀ n, ∑ i, T (b i) (S i n) = n)

omit [Fintype ι] in
private theorem cohomology_coord (i : ι) (f : F) (x : H𝟙)
    (he : ∀ m, S i (T f m) = b.repr f i • m) :
    onCohomology s q (S i) (hS i) (onCohomology s q (T f) (hT f) x) = b.repr f i • x := by
  obtain ⟨z, rfl⟩ := (relativeCoboundaries π s q).mkQ_surjective x
  rw [onCohomology_mkQ, onCohomology_mkQ, ← map_smul]
  apply congrArg (relativeCoboundaries π s q).mkQ
  exact cocycles_ext s q fun y => he (z.val y)

include hS hst hts in
/-- If the coefficient maps exhibit a finite tensor decomposition, the
resulting tensor map on relative cohomology is bijective. -/
theorem bijective_onCohomologyTensor : Function.Bijective (onCohomologyTensor s q T hT) := by
  let P : H𝟚 →ₗ[ℂ] H𝟙 ⊗[ℂ] F := ∑ i, (TensorProduct.mk ℂ H𝟙 F).flip (b i) ∘ₗ
    onCohomology s q (S i) (hS i)
  have hP (x : H𝟚) : P x = ∑ i, onCohomology s q (S i) (hS i) x ⊗ₜ[ℂ] b i := by
    simp only [P, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨P, ?_, ?_⟩
  · intro y
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul x f =>
      rw [onCohomologyTensor_tmul, hP]
      calc
        _ = ∑ i, x ⊗ₜ[ℂ] (b.repr f i • b i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [cohomology_coord s q T hT b S hS i f x (hst i f), TensorProduct.smul_tmul]
        _ = _ := by rw [← TensorProduct.tmul_sum, b.sum_repr]
  · intro x
    obtain ⟨z, rfl⟩ := (relativeCoboundaries σ s q).mkQ_surjective x
    rw [hP, map_sum]
    simp only [onCohomologyTensor_tmul, onCohomology_mkQ, ← map_sum]
    apply congrArg (relativeCoboundaries σ s q).mkQ
    apply cocycles_ext
    intro y
    let ev : relativeCocycles σ s q →ₗ[ℂ] N := {
      toFun := fun z => z.val y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    change ev _ = _
    rw [map_sum]
    exact hts (z.val y)

/-- A factorwise transformation law of a tensor decomposition descends to
cohomology for every group acting by commuting operators. -/
theorem onCohomologyTensor_group {K : Type*} [Group K] (a : Representation ℂ K M)
    (c : Representation ℂ K N) (d : Representation ℂ K F)
    (ha : ∀ X k m, π X (a k m) = a k (π X m)) (hc : ∀ X k n, σ X (c k n) = c k (σ X n))
    (he : ∀ k f m, T (d k f) (a k m) = c k (T f m)) (k : K) (x : H𝟙 ⊗[ℂ] F) :
    onCohomologyTensor s q T hT (tensorKRepresentation (inducedGroup q s a ha) d k x) =
      inducedGroup q s c hc k (onCohomologyTensor s q T hT x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x f =>
    obtain ⟨z, rfl⟩ := (relativeCoboundaries π s q).mkQ_surjective x
    rw [tensorKRepresentation_tmul, onCohomologyTensor_tmul, onCohomologyTensor_tmul,
      inducedGroup_mkQ, onCohomology_mkQ, onCohomology_mkQ, inducedGroup_mkQ]
    apply congrArg (relativeCoboundaries σ s q).mkQ
    exact cocycles_ext s q fun y => he k f (z.val y)

/-- The Leibniz law on the coefficient maps gives equivariance of the
cohomology tensor map for the induced Lie action. -/
theorem onCohomologyTensor_lie {I : Type*} [LieRing I] [LieAlgebra ℂ I]
    (a : I →ₗ⁅ℂ⁆ Module.End ℂ M) (c : I →ₗ⁅ℂ⁆ Module.End ℂ N) (d : I →ₗ⁅ℂ⁆ Module.End ℂ F)
    (ha : ∀ X Y m, π X (a Y m) = a Y (π X m)) (hc : ∀ X Y n, σ X (c Y n) = c Y (σ X n))
    (he : ∀ Y f m, T f (a Y m) + T (d Y f) m = c Y (T f m)) (Y : I) (x : H𝟙 ⊗[ℂ] F) :
    onCohomologyTensor s q T hT (tensorLieAction (inducedLie q s a ha) d Y x) =
      inducedLie q s c hc Y (onCohomologyTensor s q T hT x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x f =>
    obtain ⟨z, rfl⟩ := (relativeCoboundaries π s q).mkQ_surjective x
    rw [tensorLieAction_tmul, map_add]
    simp only [onCohomologyTensor_tmul, inducedLie_mkQ,
      onCohomology_mkQ, ← map_add]
    apply congrArg (relativeCoboundaries σ s q).mkQ
    exact cocycles_ext s q fun y => he Y f (z.val y)

end Langlands.RealReductive.Zuckerman
