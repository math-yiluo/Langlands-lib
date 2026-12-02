import Langlands.LinearAlgebra.SquareZeroGraphPairing

/-! # Stability of split square-zero graphs under adjoint endomorphisms -/

noncomputable section

open scoped TensorProduct

namespace Langlands.LinearAlgebra.SquareZeroGraphAction

open SquareZeroTensorGraph (reduce reduce_tmul idealTensor mem_lift_iff)
open SquareZeroGraphPairing (AmbientPairing formEquiv tensorPairing cross_reduce)

variable {k I P Q V W : Type*} [Field k]
  [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
  [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

local notation "R" => TrivSqZeroExt k I
local notation "X" => (R ⊗[k] P) × (R ⊗[k] Q)

/-- The reduction of a linear map between the split scalar extensions. -/
def reduceMap (g : R ⊗[k] V →ₗ[R] R ⊗[k] W) : V →ₗ[k] W :=
  reduce.comp ((g.restrictScalars k).comp (TensorProduct.mk k R V 1))

@[simp] theorem reduceMap_apply (g : R ⊗[k] V →ₗ[R] R ⊗[k] W) (x : V) :
    reduceMap g x = reduce (g (1 ⊗ₜ x)) := rfl

private theorem smul_one_tmul (r : R) (x : V) : r • ((1 : R) ⊗ₜ[k] x) = r ⊗ₜ[k] x := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private theorem inr_smul_apply (i : I) (z : R ⊗[k] V) :
    (TrivSqZeroExt.inr i : R) • z = idealTensor (i ⊗ₜ[k] reduce z) := by
  induction z using TensorProduct.inductionOn with
  | tmul r v =>
    have he : (TrivSqZeroExt.inr i : R) * r = TrivSqZeroExt.inr (r.fst • i) := by
      nth_rw 1 [← TrivSqZeroExt.inl_fst_add_inr_snd_eq r]
      simp [mul_add, TrivSqZeroExt.inr_mul_inl, op_smul_eq_smul]
    rw [TensorProduct.smul_tmul', smul_eq_mul, he, reduce_tmul, ← TensorProduct.smul_tmul,
      SquareZeroTensorGraph.idealTensor_tmul]
  | add z t hz ht =>
    simp only [smul_add, hz, ht, map_add, TensorProduct.tmul_add]

/-- Reduction commutes with the map of the split scalar extensions. -/
theorem reduce_map (g : R ⊗[k] V →ₗ[R] R ⊗[k] W) (z : R ⊗[k] V) :
    reduce (g z) = reduceMap g (reduce z) := by
  induction z using TensorProduct.inductionOn with
  | tmul r v =>
    rw [reduce_tmul, map_smul, ← smul_one_tmul, map_smul, SquareZeroTensorGraph.reduce_smul]
    rfl
  | add z t hz ht => simp only [map_add, hz, ht]

/-- On ideal-valued tensors a linear map acts through its reduction. -/
theorem map_idealTensor (g : R ⊗[k] V →ₗ[R] R ⊗[k] W) (z : I ⊗[k] V) :
    g (idealTensor z) = idealTensor (TensorProduct.map LinearMap.id (reduceMap g) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul i v =>
    rw [SquareZeroTensorGraph.idealTensor_tmul, ← smul_one_tmul, map_smul, inr_smul_apply]
    rfl
  | add z t hz ht => simp only [map_add, hz, ht]

/-- The induced first-factor endomorphism over the field. -/
def firstAction (T : Module.End R X) : Module.End k P :=
  reduceMap ((LinearMap.fst R _ _).comp (T.comp (LinearMap.inl R _ _)))

/-- The induced quotient endomorphism over the field for a map preserving the first factor. -/
def quotientAction (T : Module.End R X) : Module.End k Q :=
  reduceMap ((LinearMap.snd R _ _).comp (T.comp (LinearMap.inr R _ _)))

private theorem graph_image_iff (T : Module.End R X) (hT : ∀ p : R ⊗[k] P, (T (p, 0)).2 = 0)
    (f : P →ₗ[k] I ⊗[k] Q) (p : R ⊗[k] P) :
    T (p, idealTensor (f (reduce p))) ∈ (SquareZeroTensorGraph.lift f).1 ↔
    TensorProduct.map LinearMap.id (quotientAction T) (f (reduce p)) = f (firstAction T (reduce p)) := by
  let z := idealTensor (f (reduce p))
  have he : T (p, z) = T (p, 0) + T (0, z) := by
    rw [← map_add]
    congr 1
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  have h₁ : reduce (T (p, z)).1 = firstAction T (reduce p) := by
    rw [he, Prod.fst_add, map_add]
    have h₁₁ := reduce_map ((LinearMap.fst R _ _).comp (T.comp (LinearMap.inl R _ _))) p
    have h₁₂ := reduce_map ((LinearMap.fst R _ _).comp (T.comp (LinearMap.inr R _ _))) z
    change reduce (T (p, 0)).1 = firstAction T (reduce p) at h₁₁
    change reduce (T (0, z)).1 = _ at h₁₂
    rw [h₁₁, h₁₂]
    simp only [z, SquareZeroTensorGraph.reduce_idealTensor, map_zero, add_zero]
  have h₂ : (T (p, z)).2 = idealTensor (TensorProduct.map LinearMap.id (quotientAction T) (f (reduce p))) := by
    rw [he, Prod.snd_add, hT, zero_add]
    exact map_idealTensor ((LinearMap.snd R _ _).comp (T.comp (LinearMap.inr R _ _))) _
  rw [mem_lift_iff, h₁, h₂]
  exact ⟨fun h => by simpa using congrArg (SquareZeroTensorGraph.coefficients (k := k) (I := I)) h,
    congrArg idealTensor⟩

/-- Stability of a lifted graph is equivariance of its coefficient map for the
reduced actions on the first factor and the quotient. -/
theorem lift_stable_iff (T : Module.End R X) (hT : ∀ p : R ⊗[k] P, (T (p, 0)).2 = 0)
    (f : P →ₗ[k] I ⊗[k] Q) :
    (∀ x ∈ (SquareZeroTensorGraph.lift f).1, T x ∈ (SquareZeroTensorGraph.lift f).1) ↔
      ∀ p, TensorProduct.map LinearMap.id (quotientAction T) (f p) = f (firstAction T p) := by
  constructor
  · intro h p
    let w : R ⊗[k] P := (1 : R) ⊗ₜ p
    simpa [w] using ((graph_image_iff T hT f w).mp
      (h _ ((mem_lift_iff f (w, idealTensor (f (reduce w)))).2 rfl)))
  · intro h x hx
    obtain ⟨p, q⟩ := x
    have hq : q = idealTensor (f (reduce p)) := (mem_lift_iff f (p, q)).mp hx
    rw [hq]
    exact (graph_image_iff T hT f p).mpr (h (reduce p))

variable [Module.Finite k P]

/-- Adjoint endomorphisms preserving the original first factor make stability
of a lifted graph equivalent to the corresponding balance of its form. -/
theorem lift_stable_iff_balanced {B : AmbientPairing k I P Q} (b : Q ≃ₗ[k] Module.Dual k P)
    (T T' : Module.End R X) (hT : ∀ p : R ⊗[k] P, (T (p, 0)).2 = 0)
    (hT' : ∀ p : R ⊗[k] P, (T' (p, 0)).2 = 0)
    (hIso : ∀ u v : R ⊗[k] P, B (u, 0) (v, 0) = 0)
    (hCross : ∀ (q : Q) (p : P), (B (0, (1 : R) ⊗ₜ q) ((1 : R) ⊗ₜ p, 0)).fst = b q p)
    (hAdj : ∀ x y, B (T x) y = B x (T' y)) (f : P →ₗ[k] I ⊗[k] Q) :
    (∀ x ∈ (SquareZeroTensorGraph.lift f).1, T x ∈ (SquareZeroTensorGraph.lift f).1) ↔
      ∀ p q, formEquiv b f (firstAction T p) q = formEquiv b f p (firstAction T' q) := by
  have hb (q : Q) (p : P) : b (quotientAction T q) p = b q (firstAction T' p) := by
    let w : R ⊗[k] P := (1 : R) ⊗ₜ p
    let z : R ⊗[k] Q := (1 : R) ⊗ₜ q
    have hl : T (0, z) = ((T (0, z)).1, 0) + (0, (T (0, z)).2) :=
      Prod.ext (add_zero _).symm (zero_add _).symm
    have hr : T' (w, 0) = ((T' (w, 0)).1, 0) := Prod.ext rfl (hT' w)
    have h := congrArg TrivSqZeroExt.fst (hAdj (0, z) (w, 0))
    rw [hl, hr, map_add, LinearMap.add_apply, hIso, zero_add, cross_reduce hCross,
      cross_reduce hCross] at h
    simpa [firstAction, quotientAction, w, z] using h
  have hc (z : I ⊗[k] Q) (p : P) :
      tensorPairing b (TensorProduct.map LinearMap.id (quotientAction T) z) p =
        tensorPairing b z (firstAction T' p) := by
    induction z using TensorProduct.inductionOn with
    | tmul i q => simp [hb]
    | add z t hz ht => simp [hz, ht]
  rw [lift_stable_iff T hT]
  constructor
  · intro h p q
    simp only [SquareZeroGraphPairing.formEquiv_apply]
    rw [← h p, hc]
  · intro h p
    apply (tensorPairing b).injective
    ext q
    rw [hc]
    exact (h p q).symm

end Langlands.LinearAlgebra.SquareZeroGraphAction
