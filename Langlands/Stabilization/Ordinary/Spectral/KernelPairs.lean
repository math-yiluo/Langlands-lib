import Langlands.Stabilization.Ordinary.Spectral.KernelMoments

/-! # Trace interpolation on projected pairs of kernels -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 180000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported Classical
open Langlands.GroupScheme Langlands.TraceFormula.Ordinary
open Langlands.Analysis (compactlySupportedMulConvolution)

namespace Langlands.Stabilization.Ordinary.Spectral

open CentralDatum.Level
attribute [local instance] Measures.haar Measures.haarZ Measures.rightZ secondCountableDomain

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {A : CentralDatum F G}
    {L : A.Level} (m : L.Measures)

namespace LevelKernel

open Finset

variable {m} {J : Type*} (K : J → LevelKernel m)

def pairs : Submodule ℂ L.space := Submodule.span ℂ
  (Set.range fun p : J × J => (K p.1).test (K p.2).kernel)

private theorem sandwich {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D] [LocallyCompactSpace D]
    (dg : Measure D) [dg.IsHaarMeasure] [dg.IsInvInvariant]
    (k b : C_c(D, ℂ)) (σ : UnitaryClass.{0,0} D) :
    σ.integratedLinear dg (compactlySupportedMulConvolution dg
      (compactlySupportedMulConvolution dg k b) (UnitaryOrbit.involution k)) =
      σ.integratedLinear dg k * σ.integratedLinear dg b * (σ.integratedLinear dg k).adjoint := by
  rw [UnitaryOrbit.integrated_product, UnitaryOrbit.integrated_product,
    UnitaryOrbit.integrated_involution]

private theorem test_action (i : J) (b : C_c(L.Domain, ℂ)) (π : L.Unitary.{0}) :
    action m π ((K i).test b) = π.val.integratedLinear m.dg (K i).kernel *
      π.val.integratedLinear m.dg b * (π.val.integratedLinear m.dg (K i).kernel).adjoint := by
  have := m.lc
  have := (K i).invariant
  exact ((K i).projected b π).trans (sandwich m.dg _ _ π.val)

private theorem in_pairs (i : J) (b : C_c(L.Domain, ℂ))
    (hb : b ∈ Submodule.span ℂ (Set.range fun j => (K j).kernel)) :
    ∃ f ∈ pairs K, ∀ π : L.Unitary.{0}, action m π f = action m π ((K i).test b) := by
  let T (π : L.Unitary.{0}) := π.val.integratedLinear m.dg
  let A (π : L.Unitary.{0}) := T π (K i).kernel
  suffices ∃ f ∈ pairs K, ∀ π, action m π f = A π * T π b * (A π).adjoint by
    obtain ⟨f,hf,he⟩ := this
    exact ⟨f,hf,fun π => (he π).trans (test_action K i b π).symm⟩
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨j,rfl⟩ := hb
    exact ⟨_,Submodule.subset_span ⟨(i,j),rfl⟩,test_action K i (K j).kernel⟩
  | zero => exact ⟨0, Submodule.zero_mem _, fun π => by simp only [map_zero, mul_zero, zero_mul]⟩
  | add a b _ _ ha hb =>
    obtain ⟨f,hf,he⟩ := ha
    obtain ⟨g,hg,he'⟩ := hb
    exact ⟨f + g, Submodule.add_mem _ hf hg, fun π => by
      simp only [map_add, he π, he' π, mul_add, add_mul]⟩
  | smul c b _ hb =>
    obtain ⟨f,hf,he⟩ := hb
    exact ⟨c • f, Submodule.smul_mem _ c hf, fun π => by
      simp only [map_smul, he π]
      apply ContinuousLinearMap.ext
      intro x
      exact (map_smul (A π) c (T π b ((A π).adjoint x))).symm⟩

variable (H : KernelAlgebra (fun i => (K i).kernel))
    (ht : KernelAlgebra.Translated (fun i => (K i).kernel))

include H ht

/-- Every operator family coming from a compression test is reproduced at
any chosen finite list of classes by a linear combination of pairs. -/
theorem match_pairs (s : Finset L.Unitary.{0}) (i : J) (t : (K i).compression.tests) :
    ∃ f ∈ pairs K, ∀ π ∈ s, action m π f = action m π t.val := by
  have := m.lc
  obtain ⟨b,hb⟩ := (K i).same t
  let r := fun π : L.Unitary.{0} => π.val
  let A := fun π : L.Unitary.{0} => π.val.integratedLinear m.dg (K i).kernel
  let : ∀ π, FiniteDimensional ℂ (A π).range := (K i).finite
  obtain ⟨g,hg,he⟩ := H.match_operators ht m.dg r A s b
  obtain ⟨f,hf,hf'⟩ := in_pairs K i g hg
  refine ⟨f,hf,fun π hπ => ?_⟩
  exact (hf' π).trans ((test_action K i g π).trans ((he π hπ).trans
    ((test_action K i b π).symm.trans (hb π).symm)))

variable (tr : ∀ π : L.Unitary.{0}, Traceable m π)

theorem isolate_pairs (s : Finset L.Unitary.{0}) (π : L.Unitary.{0}) :
    ∃ f ∈ pairs K, ordinaryTrace m π (tr π) f ≠ 0 ∧
      ∀ ρ ∈ s, ρ ≠ π → ordinaryTrace m ρ (tr ρ) f = 0 := by
  have := m.lc
  obtain ⟨i,hi⟩ := H.detects m.dg π.val
  let C := (K i).compression
  obtain ⟨g,hg⟩ := C.visible_of_full π ((K i).dimension_pos π hi) ((K i).full π)
  obtain ⟨t,ht'⟩ := (K i).interpolate (insert π s) (Pi.single π (C.restrict π g))
  obtain ⟨f,hf,he⟩ := match_pairs K H ht (insert π s) i t
  have heq (ρ) (hρ : ρ ∈ insert π s) : C.matrices.tr ρ t = ordinaryTrace m ρ (tr ρ) f := by
    rw [C.ordinary ρ (tr ρ) t, ordinaryTrace_apply, ordinaryTrace_apply, he ρ hρ]
  refine ⟨f,hf,?_,fun ρ hρ hn => ?_⟩
  · have hc : C.restrict π t = C.restrict π g :=
      (ht' π (mem_insert_self _ _)).trans (Pi.single_eq_same _ _)
    have ho : C.matrices.op π t = C.matrices.op π g :=
      congrArg (LinearMap.toMatrix (C.basis π).toBasis (C.basis π).toBasis) hc
    rw [← heq π (mem_insert_self _ _)]
    change Matrix.trace (C.matrices.op π t) ≠ 0
    rw [ho]
    exact hg
  · have hc : C.restrict ρ t = 0 :=
      (ht' ρ (mem_insert_of_mem hρ)).trans (Pi.single_eq_of_ne hn _)
    have ho : C.matrices.op ρ t = 0 := by
      apply LinearMap.mem_ker.mp
      rw [C.kernel]
      exact LinearMap.mem_ker.mpr hc
    rw [← heq ρ (mem_insert_of_mem hρ)]
    change Matrix.trace (C.matrices.op ρ t) = 0
    rw [ho, Matrix.trace_zero]

theorem interpolate_pairs (s : Finset L.Unitary.{0}) (a : L.Unitary.{0} → ℂ) :
    ∃ f ∈ pairs K, ∀ ρ ∈ s, ordinaryTrace m ρ (tr ρ) f = a ρ := by
  choose f hf hv hz using isolate_pairs K H ht tr s
  let c := fun π => a π / ordinaryTrace m π (tr π) (f π)
  refine ⟨∑ π ∈ s, c π • f π, Submodule.sum_mem _ (fun π _ => Submodule.smul_mem _ _ (hf π)), ?_⟩
  intro ρ hρ
  rw [map_sum, sum_eq_single_of_mem ρ hρ, map_smul, smul_eq_mul, div_mul_cancel₀ _ (hv ρ)]
  intro π _ hn
  rw [map_smul, hz π ρ hρ hn.symm, smul_zero]

end LevelKernel
end Langlands.Stabilization.Ordinary.Spectral
