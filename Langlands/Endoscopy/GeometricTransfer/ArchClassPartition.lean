import Langlands.Endoscopy.GeometricTransfer.ArchStablePartition
import Langlands.Endoscopy.GeometricTransfer.ArchClassFiber
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # The measured transpose as a sum over individual semisimple classes -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer
open Langlands.GroupScheme HaarLine
open SimultaneousTransfer Transfer.Archimedean Weighted.OrbitalGerm
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

section Tensor
variable {ι₀ : Type*} [Fintype ι₀] {B : ι₀ → Type*} [∀ i, AddCommGroup (B i)] [∀ i, Module ℂ (B i)]
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (e : (∀ i, B i) ≃ₗ[ℂ] Y)
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H]

/-- Distribute the common dual Haar line over a finite decomposition. -/
def measuredAssembly (H : Type*) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] :
    (∀ i, B i ⊗[ℂ] DualMes H) ≃ₗ[ℂ] Y ⊗[ℂ] DualMes H :=
  (TensorProduct.piLeft ℂ (DualMes H) B).symm.trans
    (TensorProduct.congr e (LinearEquiv.refl ℂ _))

theorem measuredAssembly_tmul (d : ∀ i, B i) (m : DualMes H) :
    measuredAssembly e H (fun i => d i ⊗ₜ[ℂ] m) = e d ⊗ₜ[ℂ] m := by
  let g := TensorProduct.piLeft ℂ (DualMes H) B
  change TensorProduct.congr e (LinearEquiv.refl ℂ _) (g.symm (g (d ⊗ₜ[ℂ] m))) = _
  rw [g.symm_apply_apply, TensorProduct.congr_tmul]
  rfl

theorem measuredAssembly_coord (dh : Measure H) [dh.IsHaarMeasure]
    (d : ∀ i, B i ⊗[ℂ] DualMes H) :
    distCoord dh Y (measuredAssembly e H d) = e (fun i => distCoord dh (B i) (d i)) := by
  have hm : dualCoord dh (covector dh) = 1 := by change coord dh (vector dh) = 1; simp
  let a := fun i => distCoord dh (B i) (d i)
  change _ = e a
  have he : d = fun i => a i ⊗ₜ[ℂ] covector dh := by
    funext i
    apply (distCoord dh (B i)).injective
    change a i = distCoord dh (B i) (a i ⊗ₜ[ℂ] covector dh)
    simp [distCoord, hm]
  conv => lhs; rw [he, measuredAssembly_tmul]
  simp [distCoord, hm]
end Tensor

universe u
namespace ArchIntegrals.Parameters.ClassFiber
variable {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ} {N : NormData α θ}
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {D : SourceData α} {M : Neutral D} {S : StableData E}
  {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
  [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
  {h : SourceConverges D V} {k : StableConverges S W}
  {R : ∀ δ : N.rows E, N.Representatives E δ.val}
  {T : ∀ p : Regular φ, StableRepresentatives φ p} {b : N.Pairs E → ℂˣ}
  {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable {C : Parameters N E V W P Q} {O : Set (rationalPoints G)} {U : Set (rationalPoints H)}
  {rel : rationalPoints H → rationalPoints H → Prop} (A : C.ClassFiber O U rel)

/-- Index the nonempty target classes by the realized parameter image. -/
def fibers : TargetFibers E W Q (C.tgt '' U) U where
  value := C.tgt
  continuous := C.continuous_tgt
  smooth := C.smooth_tgt
  invariant := C.invariant_tgt
  constant := C.stable_tgt
  jordan := A.target
  mem := A.target_mem

section
omit [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
omit [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]

theorem piece_class (i : C.tgt '' U) : ∃ r ∈ U, A.fibers.piece i =
    {t | TwistedSemisimple θ t ∧ rel r t} := by
  obtain ⟨r, hr, he⟩ := i.prop
  refine ⟨r, hr, Set.ext fun t => and_congr_right fun ht => ?_⟩
  change C.tgt t = i.val ↔ rel r t
  rw [A.classes r t ((A.target_iff r).mp hr).1 ht, he, eq_comm]

theorem piece_mem (i : C.tgt '' U) (t : rationalPoints H) (ht : TwistedSemisimple θ t) :
    t ∈ A.fibers.piece i ↔ C.tgt t ∈ ({i.val} : Set Q) := and_iff_right ht

end

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q]
  (L : I D M V h →L[ℂ] SI S W k T)
  (ht : (matching N D M S V W h k R T b).IsTransfer L.toLinearMap)
  (hc : ∀ g, Continuous (fun p => stable S W k T p g)) (hd : Dense (N.rows E))
  (dh : Measure (rationalPoints H)) [dh.IsHaarMeasure]

/-- Assemble measured stable distributions without choosing a Haar measure. -/
def measuredSum (k : StableConverges S W) (T : ∀ p : Regular φ, StableRepresentatives φ p) :
    (∀ i, stableOver S W k T (A.fibers.piece i) ⊗[ℂ] DualMes (rationalPoints H)) ≃ₗ[ℂ]
    stableOver S W k T U ⊗[ℂ] DualMes (rationalPoints H) :=
  letI := A.finite_image.fintype
  measuredAssembly (B := fun i => ↥(stableOver S W k T (A.fibers.piece i)))
    (Y := ↥(stableOver S W k T U)) (A.fibers.stableSum k T) (rationalPoints H)

/-- Transfer with target restricted to the single realized class at `i`. -/
def transferPiece (i : C.tgt '' U) :
    stableOver S W k T (A.fibers.piece i) ⊗[ℂ] DualMes (rationalPoints H) →ₗ[ℂ]
    sourceOver D M V h O ⊗[ℂ] DualMes (rationalPoints G) :=
  C.measuredOver L ht hc hd (finite_singleton A.value) (finite_singleton i.val)
    (fun _ hq => by rw [mem_singleton_iff.mp hq]; exact A.maps i.prop) A.source A.target
    A.source_mem (A.piece_mem i) dh

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
/-- The measured transfer on a full norm fiber is the sum of its individual transfers. -/
theorem transferGeom_sum
    (d : ∀ i, stableOver S W k T (A.fibers.piece i) ⊗[ℂ] DualMes (rationalPoints H)) :
    letI := A.finite_image.fintype
    A.transferGeom L ht hc hd dh (A.measuredSum k T d) =
      ∑ i, A.transferPiece L ht hc hd dh i (d i) := by
  let _ := A.finite_image.fintype
  apply (distCoord D.dg ↥(sourceOver D M V h O)).injective
  rw [map_sum]
  unfold transferGeom transferPiece measuredOver measuredSum
  simp only [withDualMes_coord, measuredAssembly_coord]
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  rw [Submodule.coe_sum, sum_apply, transferOver_apply, TargetFibers.stableSum_apply]
  rfl

end ArchIntegrals.Parameters.ClassFiber
end Langlands.Endoscopy.GeometricTransfer
