import Langlands.Representation.RealReductive.CartanIncidenceLiftStatement
import Langlands.Representation.RealReductive.CartanIncidenceGraphProof
import Langlands.Representation.RealReductive.ProductExponentialTangentProof

open Module Topology Langlands.RealReductive.AdjointEnd Langlands.LinearLieGroup
open Langlands.LinearAlgebra.WeightedBasis Langlands.RealReductive.AdjointCentralizer
open scoped TensorProduct
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v
attribute [local instance] normedRing normedAlgebra normedAlgebraReal completeSpace
  finiteDimensionalReal
attribute [local instance high] normedSpaceReal
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

set_option maxHeartbeats 2200000 in
theorem cartanIncidenceLift
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : CartanIncidenceLiftStatement R := by
  intro h hh B f W r L E Y H C w P k
  obtain ⟨m,n,l,p,q,hp,hq,hl⟩ := cartanIncidenceGraph R h hh B f W r k
  refine ⟨m,n,l,p,q,hp,hq,?_⟩
  intro d a g N T D hr γ K x y hN hT hloc hdet
  have hγ : γ 0 = g := by simp [γ]
  obtain ⟨hk,hn,hi,hu,ht,he⟩ := hloc.self_of_nhds
  rw [hγ] at he
  have hk' := mem_centralizerGroup.mp hk
  have hn' := mem_centralizerGroup.mp hn
  obtain ⟨hqy,⟨c,hc,hcs,hcp⟩,e,J,he',hker,hJ⟩ := hl g (N 0) (T 0) D hr hk'.lie hn'.lie
    hn'.2.1 hi hu ht (congrArg Units.val he) hdet
  let u := fun t => (((R.toUnits (γ t)).val, (R.complexAdjointUnits (γ t)).val),
    (N t).val, (T t).val, c (T t).val)
  have h0 : u 0 = y := by simp only [u, y, hγ, hc, x]
  obtain ⟨_,hx,hA,hdx⟩ := productExponentialTangent R d a g
  have hs : ContDiffAt ℝ 1 u 0 := (hx.contDiffAt.prodMk hA.contDiffAt).prodMk
    (hN.prodMk (hT.prodMk (hcs.comp 0 hT)))
  have heq : p ∘ u =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hloc, hT.continuousAt.eventually hcp] with t ht' hc'
    obtain ⟨_,hn',hi',_,ht'',he''⟩ := ht'
    have hn'' := mem_centralizerGroup.mp hn'
    exact hc' (γ t) (N t).val hn''.lie hn''.2.1 hi' ht'' (congrArg Units.val he'')
  have du := (hs.differentiableAt one_ne_zero).hasFDerivAt
  have dp := ((hp.contDiffAt (u 0) (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
  have hpu (v) : fderiv ℝ p y (fderiv ℝ u 0 v) = 0 := by
    have hz := heq.fderiv_eq (𝕜 := ℝ)
    rw [(dp.comp 0 du).fderiv, h0] at hz
    change ((fderiv ℝ p y).comp (fderiv ℝ u 0)) v = 0
    rw [hz]
    simp
  let π : H →L[ℝ] A := (ContinuousLinearMap.fst ℝ A E).comp (ContinuousLinearMap.fst ℝ _ _)
  have hxu (v) : (fderiv ℝ u 0 v).1.1 = x * (a.equivFun.symm v : A) := by
    change (π.comp (fderiv ℝ u 0)) v = _
    rw [← (π.hasFDerivAt.comp 0 du).fderiv]
    exact hdx v
  refine ⟨hqy,u,h0,hs,heq.mono (fun _ ht => ⟨rfl,ht⟩),?_,e,J,he',?_,hJ.1⟩
  · intro v hv
    obtain ⟨X,hX⟩ := (hker v hv).2
    refine ⟨a.equivFun X, sub_eq_zero.mp ?_⟩
    apply (hker _ (by rw [map_sub, hpu, hv, sub_zero])).1
    change (fderiv ℝ u 0 (a.equivFun X)).1.1 - v.1.1 = 0
    rw [hxu, a.equivFun.symm_apply_apply, hX.1, sub_self]
  · intro j v z
    obtain ⟨X,hX⟩ := (hker v (hpu _)).2
    have heX : X = a j := by
      apply Subtype.ext
      apply (R.toUnits g).mul_right_inj.mp
      rw [show v.1.1 = (R.toUnits g).val * (a j : A) by
        dsimp only [v]
        rw [hxu]
        simp [x]] at hX
      exact hX.1.symm
    subst X
    exact hX

end Langlands.RealReductive
