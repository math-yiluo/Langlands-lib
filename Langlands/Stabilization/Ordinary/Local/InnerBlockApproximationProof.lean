import Langlands.Stabilization.Ordinary.Local.InnerBlockApproximation
import Langlands.BaseChange.FiniteAlgebraUnits

/-! # Approximation in a basis and descent of invertibility -/

open Langlands.Global Topology
open scoped TensorProduct

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

universe u v

namespace InnerBlock

section Coordinates

variable {F L A : Type*} [Field F] [Field L] [Algebra F L] [Ring A] [Algebra F A]
  {ι : Type*} [Fintype ι]

private theorem coordinates (b : Module.Basis ι F A) (x : A) :
    (b.baseChange L).equivFun (1 ⊗ₜ[F] x) = fun i => algebraMap F L (b.equivFun x i) := by
  funext i
  simp only [Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul,
    Algebra.algebraMap_eq_smul_one]

private theorem reconstruct (b : Module.Basis ι F A) (x : ι → F) :
    (b.baseChange L).equivFun.symm (fun i => algebraMap F L (x i)) =
      1 ⊗ₜ[F] (b.equivFun.symm x) := by
  apply (b.baseChange L).equivFun.injective
  rw [LinearEquiv.apply_symm_apply, coordinates, LinearEquiv.apply_symm_apply]

private theorem continuous_reconstruct (b : Module.Basis ι F A)
    [TopologicalSpace L] [IsTopologicalRing L] [TopologicalSpace (L ⊗[F] A)]
    [IsModuleTopology L (L ⊗[F] A)] : Continuous (b.baseChange L).equivFun.symm := by
  let := IsModuleTopology.toContinuousAdd L (L ⊗[F] A)
  let := IsModuleTopology.toContinuousSMul L (L ⊗[F] A)
  exact IsModuleTopology.continuous_of_linearMap (b.baseChange L).equivFun.symm.toLinearMap

private theorem descent [Module.Finite F A] (x : A) (h : IsUnit (1 ⊗ₜ[F] x : L ⊗[F] A)) :
    IsUnit x := by
  let b := Module.finBasis F A
  let f : A →ₐ[F] L ⊗[F] A := Algebra.TensorProduct.includeRight
  have hi : Function.Injective f := by
    intro a c he
    change (1 ⊗ₜ[F] a : L ⊗[F] A) = 1 ⊗ₜ[F] c at he
    have he' := congrArg (b.baseChange L).equivFun he
    rw [coordinates, coordinates] at he'
    exact b.equivFun.injective (funext fun i => (algebraMap F L).injective (congrFun he' i))
  have hx : Function.Injective (LinearMap.mulLeft F x) := by
    intro a c he
    change x * a = x * c at he
    apply hi
    have hu : IsUnit (f x) := h
    apply hu.mul_left_cancel
    rw [← map_mul, ← map_mul, he]
  exact IsUnit.isUnit_iff_mulLeft_bijective.mpr ⟨hx, LinearMap.surjective_of_injective hx⟩

end Coordinates

variable {F : Type u} [Field F] [NumberField F] (S : Finset (FinitePlace F))
  (A : Type v) [Ring A] [Algebra F A] [Module.Finite F A]

private abbrev Ambient := (∀ w : InfinitePlace F, InfiniteCompletion F w ⊗[F] A) ×
  (∀ p : S, FiniteCompletion F p.val ⊗[F] A)

private def extend (a : A) : Ambient S A := (fun _ => 1 ⊗ₜ[F] a, fun _ => 1 ⊗ₜ[F] a)

variable [∀ w : InfinitePlace F, TopologicalSpace (InfiniteCompletion F w ⊗[F] A)]
  [∀ p : S, TopologicalSpace (FiniteCompletion F p.val ⊗[F] A)]
  [∀ w : InfinitePlace F, IsModuleTopology (InfiniteCompletion F w) (InfiniteCompletion F w ⊗[F] A)]
  [∀ p : S, IsModuleTopology (FiniteCompletion F p.val) (FiniteCompletion F p.val ⊗[F] A)]

private theorem dense_extend : DenseRange (extend S A) := by
  let b := Module.finBasis F A
  let B := (∀ w : InfinitePlace F, InfiniteCompletion F w) × (∀ p : S, FiniteCompletion F p.val)
  let f : (Fin (Module.finrank F A) → B) → Ambient S A := fun z =>
    (fun w => (b.baseChange (InfiniteCompletion F w)).equivFun.symm (fun i => (z i).1 w),
      fun p => (b.baseChange (FiniteCompletion F p.val)).equivFun.symm (fun i => (z i).2 p))
  have hc : Continuous f := by
    refine Continuous.prodMk (continuous_pi fun w => (continuous_reconstruct b).comp ?_)
      (continuous_pi fun p => (continuous_reconstruct b).comp ?_)
    · exact continuous_pi fun i => (continuous_apply w).comp
        (continuous_fst.comp (continuous_apply i))
    · exact continuous_pi fun i => (continuous_apply p).comp
        (continuous_snd.comp (continuous_apply i))
  have hs : Function.Surjective f := by
    intro z
    refine ⟨fun i => (fun w => (b.baseChange (InfiniteCompletion F w)).equivFun (z.1 w) i,
      fun p => (b.baseChange (FiniteCompletion F p.val)).equivFun (z.2 p) i), ?_⟩
    exact Prod.ext (funext fun _ => LinearEquiv.symm_apply_apply _ _)
      (funext fun _ => LinearEquiv.symm_apply_apply _ _)
  have hd := hs.denseRange.comp (DenseRange.piMap fun _ : Fin (Module.finrank F A) =>
    denseRange_numberFieldFiniteCompletionDiagonal F S) hc
  intro z
  refine closure_mono ?_ (hd z)
  rintro _ ⟨x, rfl⟩
  exact ⟨b.equivFun.symm x, Prod.ext (funext fun _ => (reconstruct b x).symm)
    (funext fun _ => (reconstruct b x).symm)⟩

private theorem dense_diagonal : DenseRange (diagonal S A) := by
  let val : LocalUnits S A → Ambient S A := fun z => (fun w => (z.1 w).val, fun p => (z.2 p).val)
  have ho : IsOpenEmbedding val :=
    (IsOpenEmbedding.piMap fun w : InfinitePlace F =>
      BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := InfiniteCompletion F w)
        (A := InfiniteCompletion F w ⊗[F] A)).prodMap
    (IsOpenEmbedding.piMap fun p : S =>
      BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := FiniteCompletion F p.val)
        (A := FiniteCompletion F p.val ⊗[F] A))
  intro z
  apply mem_closure_iff_nhds.mpr
  intro W hW
  obtain ⟨a, y, hy, he⟩ := (dense_extend S A).mem_nhds (ho.isOpenMap.image_mem_nhds hW)
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hu : IsUnit a := descent (L := InfiniteCompletion F w) a
    ⟨y.1 w, congrFun (congrArg Prod.fst he) w⟩
  exact ⟨y, hy, hu.unit, ho.injective he.symm⟩

end InnerBlock

/-- Approximation and vanishing in the units of a finite-dimensional algebra. -/
theorem innerBlockApproximation : InnerBlockApproximationStatement.{u,v} := by
  intro F _ _ S A _ _ _
  let : ∀ w : InfinitePlace F, TopologicalSpace (InfiniteCompletion F w ⊗[F] A) :=
    fun w => moduleTopology (InfiniteCompletion F w) _
  let : ∀ p : S, TopologicalSpace (FiniteCompletion F p.val ⊗[F] A) :=
    fun p => moduleTopology (FiniteCompletion F p.val) _
  have hd := InnerBlock.dense_diagonal S A
  refine ⟨hd, ?_⟩
  intro O e ho he hz
  have hzero : Set.EqOn e (fun _ => 0) (O ∩ Set.range (InnerBlock.diagonal S A)) := by
    rintro _ ⟨hx, a, rfl⟩
    exact hz a hx
  exact hzero.of_subset_closure he continuousOn_const Set.inter_subset_left
    (hd.open_subset_closure_inter ho)

end Langlands.Stabilization.Ordinary.Local
