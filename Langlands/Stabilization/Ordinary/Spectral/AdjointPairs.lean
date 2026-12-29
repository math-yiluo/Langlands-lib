import Langlands.Stabilization.Ordinary.Spectral.KernelPairs

/-! # Trace interpolation with involuted middle kernels -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 180000

open CategoryTheory AlgebraicGeometry MeasureTheory Finset
open scoped CategoryTheory.MonObj CompactlySupported Classical
open Langlands.GroupScheme Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Ordinary.Spectral.LevelKernel

open CentralDatum.Level
attribute [local instance] Measures.haar Measures.haarZ Measures.rightZ secondCountableDomain

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {A : CentralDatum F G}
    {L : A.Level} {m : L.Measures} {J : Type*} (K : J → LevelKernel m)

/-- The middle functions need no finite-rank or lifting property. -/
def middle (i : J) : C_c(L.Domain, ℂ) := UnitaryOrbit.involution (K i).kernel

def adjointPairs : Submodule ℂ L.space :=
  Submodule.span ℂ (Set.range fun p : J × J => (K p.1).test (middle K p.2))

variable (H : KernelAlgebra (middle K)) (ht : KernelAlgebra.Translated (middle K))

include H in
theorem detects_outer (π : L.Unitary.{0}) :
    ∃ i, π.val.integratedLinear m.dg (K i).kernel ≠ 0 := by
  have := m.lc
  obtain ⟨i,hi⟩ := H.detects m.dg π.val
  have := (K i).invariant
  refine ⟨i,fun hz => hi ?_⟩
  rw [middle, UnitaryOrbit.integrated_involution, hz, map_zero]

open private test_action from Langlands.Stabilization.Ordinary.Spectral.KernelPairs

private def compressMap {V W : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [CompleteSpace W] (B : W →L[ℂ] W)
    (T : V →ₗ[ℂ] (W →L[ℂ] W)) : V →ₗ[ℂ] (W →L[ℂ] W) :=
  (LinearMap.mulRight ℂ B.adjoint).comp ((LinearMap.mulLeft ℂ B).comp T)

private theorem scaled_trace {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (e : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V)
    (h : (Module.finrank ℂ V : ℂ) ≠ 0) (a : ℂ) :
    Matrix.trace (LinearMap.toMatrix e.toBasis e.toBasis
      ((a / (Module.finrank ℂ V : ℂ)) • (1 : Module.End ℂ V))) = a := by
  rw [map_smul, LinearMap.toMatrix_one, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, div_mul_cancel₀ _ h]

include H ht

/-- Reproduce all compressed operators simultaneously on a finite list.
The span is taken after projection, which need not come with a linear choice of lifts. -/
theorem match_adjoint (s : Finset L.Unitary.{0}) (i : J) (t : (K i).compression.tests) :
    ∃ f ∈ adjointPairs K, ∀ π ∈ s, action m π f = action m π t.val := by
  have := m.lc
  obtain ⟨b,hb⟩ := (K i).same t
  let r := fun π : L.Unitary.{0} => π.val
  let B := fun π : L.Unitary.{0} => π.val.integratedLinear m.dg (K i).kernel
  let : ∀ π, FiniteDimensional ℂ (B π).range := (K i).finite
  obtain ⟨g,hg,he⟩ := H.match_operators ht m.dg r B s b
  let E := fun π : ↥s => UnitaryOrbit.Space r π.val
  let T : L.space →ₗ[ℂ] (∀ π : ↥s, E π →L[ℂ] E π) := LinearMap.pi fun π => action m π.val
  let U : C_c(L.Domain, ℂ) →ₗ[ℂ] (∀ π : ↥s, E π →L[ℂ] E π) := LinearMap.pi fun π =>
    compressMap (B π.val) (π.val.val.integratedLinear m.dg)
  have hs : Submodule.span ℂ (Set.range (middle K)) ≤ ((adjointPairs K).map T).comap U := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    exact ⟨_, Submodule.subset_span ⟨(i,j),rfl⟩, funext fun π => test_action K i _ π.val⟩
  obtain ⟨f,hf,heq⟩ := hs hg
  refine ⟨f,hf,fun π hπ => ?_⟩
  exact (congrFun heq ⟨π,hπ⟩).trans ((he π hπ).trans
    ((test_action K i b π).symm.trans (hb π).symm))

variable (tr : ∀ π : L.Unitary.{0}, Traceable m π)

theorem interpolate_adjoint (s : Finset L.Unitary.{0}) (a : L.Unitary.{0} → ℂ) :
    ∃ f ∈ adjointPairs K, ∀ π ∈ s, ordinaryTrace m π (tr π) f = a π := by
  have one (π : L.Unitary.{0}) : ∃ f ∈ adjointPairs K, ordinaryTrace m π (tr π) f = a π ∧
      ∀ ρ ∈ s, ρ ≠ π → ordinaryTrace m ρ (tr ρ) f = 0 := by
    obtain ⟨i,hi⟩ := detects_outer K H π
    let C := (K i).compression
    let n := Module.finrank ℂ (C.space π)
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ((K i).dimension_pos π hi).ne'
    let R : Module.End ℂ (C.space π) := (a π / (n : ℂ)) • 1
    obtain ⟨t,ht'⟩ := (K i).interpolate (insert π s) (Pi.single π R)
    obtain ⟨f,hf,he⟩ := match_adjoint K H ht (insert π s) i t
    have heq (ρ) (hρ : ρ ∈ insert π s) : C.matrices.tr ρ t = ordinaryTrace m ρ (tr ρ) f := by
      rw [C.ordinary ρ (tr ρ) t, ordinaryTrace_apply, ordinaryTrace_apply, he ρ hρ]
    refine ⟨f,hf,?_,fun ρ hρ h => ?_⟩
    · have hr : C.restrict π t = R := (ht' π (mem_insert_self _ _)).trans (Pi.single_eq_same _ _)
      have ho : C.matrices.op π t = LinearMap.toMatrix (C.basis π).toBasis (C.basis π).toBasis R :=
        congrArg (LinearMap.toMatrix (C.basis π).toBasis (C.basis π).toBasis) hr
      let := C.finite π
      exact (heq π (mem_insert_self _ _)).symm.trans
        ((congrArg Matrix.trace ho).trans (scaled_trace (C.basis π) hn (a π)))
    · have hr : C.restrict ρ t = 0 := (ht' ρ (mem_insert_of_mem hρ)).trans (Pi.single_eq_of_ne h _)
      have ho : C.matrices.op ρ t = 0 := by
        apply LinearMap.mem_ker.mp
        rw [C.kernel]
        exact LinearMap.mem_ker.mpr hr
      exact (heq ρ (mem_insert_of_mem hρ)).symm.trans
        ((congrArg Matrix.trace ho).trans (Matrix.trace_zero _ _))
  choose f hf he hz using one
  refine ⟨∑ π ∈ s, f π, Submodule.sum_mem _ (fun π _ => hf π), fun ρ hρ => ?_⟩
  rw [map_sum, sum_eq_single_of_mem ρ hρ, he ρ]
  exact fun π _ h => hz π ρ hρ h.symm

end Langlands.Stabilization.Ordinary.Spectral.LevelKernel
