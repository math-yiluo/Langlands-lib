import Langlands.Stabilization.Ordinary.Spectral.MixedOuter

/-! Interpolation with separate outer and middle families of level kernels. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5400

open CategoryTheory AlgebraicGeometry MeasureTheory Finset
open scoped CategoryTheory.MonObj CompactlySupported Classical
open Langlands.GroupScheme Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Ordinary.Spectral

open CentralDatum.Level
attribute [local instance] Measures.haar Measures.haarZ Measures.rightZ secondCountableDomain

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {A : CentralDatum F G}
    {L : A.Level} {m : L.Measures}

namespace LevelKernel

open private test_action from Langlands.Stabilization.Ordinary.Spectral.KernelPairs
open private compressMap scaled_trace from Langlands.Stabilization.Ordinary.Spectral.AdjointPairs

variable {J I : Type*} (K : J → LevelKernel m) (b : I → C_c(L.Domain, ℂ))

/-- The outer family can be restricted while the middle family stays translation stable. -/
def sandwiches : Submodule ℂ L.space :=
  Submodule.span ℂ (Set.range fun p : J × I => (K p.1).test (b p.2))

variable (H : KernelAlgebra b) (ht : KernelAlgebra.Translated b)

include H ht in
theorem match_sandwich (s : Finset L.Unitary.{0}) (j : J) (t : (K j).compression.tests) :
    ∃ f ∈ sandwiches K b, ∀ π ∈ s, action m π f = action m π t.val := by
  have := m.lc
  obtain ⟨a,ha⟩ := (K j).same t
  let r := fun π : L.Unitary.{0} => π.val
  let B := fun π : L.Unitary.{0} => π.val.integratedLinear m.dg (K j).kernel
  let : ∀ π, FiniteDimensional ℂ (B π).range := (K j).finite
  obtain ⟨g,hg,he⟩ := H.match_operators ht m.dg r B s a
  let E := fun π : ↥s => UnitaryOrbit.Space r π.val
  let T : L.space →ₗ[ℂ] (∀ π : ↥s, E π →L[ℂ] E π) := LinearMap.pi fun π => action m π.val
  let U : C_c(L.Domain, ℂ) →ₗ[ℂ] (∀ π : ↥s, E π →L[ℂ] E π) := LinearMap.pi fun π =>
    compressMap (B π.val) (π.val.val.integratedLinear m.dg)
  have hs : Submodule.span ℂ (Set.range b) ≤ ((sandwiches K b).map T).comap U := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact ⟨_,Submodule.subset_span ⟨(j,i),rfl⟩,funext fun π => test_action K j _ π.val⟩
  obtain ⟨f,hf,hf'⟩ := hs hg
  exact ⟨f,hf,fun π hπ => (congrFun hf' ⟨π,hπ⟩).trans ((he π hπ).trans
    ((test_action K j a π).symm.trans (ha π).symm))⟩

variable (tr : ∀ π : L.Unitary.{0}, Traceable m π)
    (hd : ∀ π : L.Unitary.{0}, ∃ j, π.val.integratedLinear m.dg (K j).kernel ≠ 0)

include H ht hd in
/-- The outer family need only detect each class. -/
theorem interpolate_sandwiches (s : Finset L.Unitary.{0}) (a : L.Unitary.{0} → ℂ) :
    ∃ f ∈ sandwiches K b, ∀ π ∈ s, ordinaryTrace m π (tr π) f = a π := by
  have one (π : L.Unitary.{0}) : ∃ f ∈ sandwiches K b, ∀ σ ∈ s,
      ordinaryTrace m σ (tr σ) f = (Pi.single π (a π) : L.Unitary.{0} → ℂ) σ := by
    obtain ⟨j,hj⟩ := hd π
    let C := (K j).compression
    let n := Module.finrank ℂ (C.space π)
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ((K j).dimension_pos π hj).ne'
    let B : Module.End ℂ (C.space π) := (a π / (n : ℂ)) • 1
    obtain ⟨t,he⟩ := (K j).interpolate s (Pi.single π B)
    obtain ⟨f,hf,he'⟩ := match_sandwich K b H ht s j t
    refine ⟨f,hf,fun σ hσ => ?_⟩
    have htr : C.matrices.tr σ t = ordinaryTrace m σ (tr σ) f := by
      rw [C.ordinary σ (tr σ) t, ordinaryTrace_apply, ordinaryTrace_apply, he' σ hσ]
    rw [← htr]
    by_cases h : σ = π
    · subst σ
      rw [Pi.single_eq_same]
      have hr : C.restrict π t = B := (he π hσ).trans (Pi.single_eq_same _ _)
      have hm : C.matrices.op π t = LinearMap.toMatrix (C.basis π).toBasis (C.basis π).toBasis B :=
        congrArg (LinearMap.toMatrix (C.basis π).toBasis (C.basis π).toBasis) hr
      let := C.finite π
      exact (congrArg Matrix.trace hm).trans (scaled_trace (C.basis π) hn (a π))
    · rw [Pi.single_eq_of_ne h]
      have hr : C.restrict σ t = 0 := (he σ hσ).trans (Pi.single_eq_of_ne h _)
      have hm : C.matrices.op σ t = 0 := by
        apply LinearMap.mem_ker.mp
        rw [C.kernel]
        exact LinearMap.mem_ker.mpr hr
      exact (congrArg Matrix.trace hm).trans (Matrix.trace_zero _ _)
  choose f hf he using one
  refine ⟨∑ π ∈ s, f π, Submodule.sum_mem _ (fun π _ => hf π),fun σ hσ => ?_⟩
  rw [map_sum, sum_eq_single_of_mem σ hσ, he σ σ hσ, Pi.single_eq_same]
  exact fun π _ h => (he π σ hσ).trans (Pi.single_eq_of_ne h.symm _)

end LevelKernel

namespace KernelRank.Factors

variable {Q : ∀ v : L.V, Factors (Langlands.Global.PlaceGroupPoints F G v.val)} (R : Realization m Q)

/-- Only the outer index carries the additional left finiteness condition. -/
def Realization.pairs : Submodule ℂ L.space :=
  LevelKernel.sandwiches (fun j : OuterIndex Q => R.level (forget j)) (LevelKernel.middle R.level)

theorem Realization.interpolate_pairs (h : ∀ v, OuterFamily (Q v).restricted)
    (tr : ∀ π : L.Unitary.{0}, Traceable m π) (s : Finset L.Unitary.{0}) (a : L.Unitary.{0} → ℂ) :
    ∃ f ∈ R.pairs, ∀ π ∈ s, ordinaryTrace m π (tr π) f = a π :=
  LevelKernel.interpolate_sandwiches (fun j : OuterIndex Q => R.level (forget j))
    (LevelKernel.middle R.level) R.middle.1 R.middle.2 tr
    (LevelKernel.detects_outer _ (R.outer_algebra h)) s a

end KernelRank.Factors
end Langlands.Stabilization.Ordinary.Spectral
