import Langlands.Representation.RealReductive.CartanIncidenceCoordinatesStatement
import Langlands.Representation.RealReductive.CartanIncidenceLiftProof
import Langlands.Representation.RealReductive.CartanChartJacobianProof
import Langlands.Representation.RealReductive.CentralMatrixCoordinatesProof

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
attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxHeartbeats 2500000 in
theorem cartanIncidenceCoordinates
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : CartanIncidenceCoordinatesStatement R := by
  intro h hh B f hf W d a L E C w P ι τ n κ
  obtain ⟨φ,μ,hμ,hφ,hl⟩ := centralMatrixCoordinates R
  obtain ⟨σ,s,b,c,hc,hQ⟩ := cartanChartJacobian R h hh B f hf W κ μ hμ d a
  refine ⟨φ,σ,s,b,c,hc,hl,?_⟩
  intro ρ r k
  obtain ⟨Q,hval,hjac⟩ := hQ (fun j => φ (ρ j) j)
  obtain ⟨m,n',l,p,q,hp,hq,hgraph⟩ := cartanIncidenceLift R h hh B f W r k
  let Y := Fin W.n → ℂ
  let H := (A × E) × E × E × Y
  let π : H →ₗ[ℝ] A := (LinearMap.fst _ _ _).comp (LinearMap.fst _ _ _)
  let U : H →ₗ[ℝ] E := (LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _)
  let V : H →ₗ[ℝ] E := (LinearMap.fst _ _ _).comp ((LinearMap.snd _ _ _).comp (.snd _ _ _))
  let ψ := fun y : H => (π y, U y, V y, q y)
  have hψ : HasPolynomialCoordinates ψ := (.linear π : HasPolynomialCoordinates π).pair
    ((.linear U : HasPolynomialCoordinates U).pair ((.linear V : HasPolynomialCoordinates V).pair hq))
  let Z : PolynomialMatrixChart A d := {
    E := H
    F := ((Fin m → ℝ) × (Fin n' → ℝ)) × (Fin l → ℝ) × Y
    π := π
    p := p
    q := fun y => Q (ψ y)
    polyP := hp
    polyQ := hψ.post Q }
  refine ⟨Z,?_⟩
  intro g N T D hr γ K x Δ hN hT hloc hdet δ z
  let y : H := ((x, (R.complexAdjointUnits g).val), (N 0).val, (T 0).val, D.arg)
  obtain ⟨hqy,u,h0,hs,he,hker,e,J,he',hvar,hprod⟩ := hgraph d a g N T D hr hN hT hloc hdet
  change u 0 = y at h0
  let LQ := fun y : H => Q (ψ y)
  let M := Matrix.of fun i j => fderiv ℝ LQ y (fderiv ℝ u 0 (Pi.single j 1)) i
  refine ⟨M.det,⟨u,hs,he,?_,?_,?_⟩,?_⟩
  · rw [h0]
    exact hker
  · rw [h0]
    change Q (x,(N 0).val,(T 0).val,q y) = z
    rw [show q y = _ from hqy]
    exact hval _ _ _ _
  · rw [h0]
  obtain ⟨hk,_,hi,_,ht,_⟩ := hloc.self_of_nhds
  have hc' := (mem_centralizerGroup.mp hk).2.1
  have h := hjac x (N 0).val (T 0).val (K 0).val ((T 0)⁻¹).val e J
    (fun j => hφ (ρ j) j x) hi ht hc' he'
  dsimp only at h
  have dq := ((hq.contDiffAt y (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
  have dψ := π.toContinuousLinearMap.hasFDerivAt.prodMk
    (U.toContinuousLinearMap.hasFDerivAt.prodMk (V.toContinuousLinearMap.hasFDerivAt.prodMk dq))
  have dQ := Q.toContinuousLinearMap.hasFDerivAt.comp y dψ
  let ξ := fun j => e.symm ((1 : ℂ) ⊗ₜ[ℝ] a j)
  let ZN := fun j => -((N 0).val * LieAlgebra.ad ℂ L (P (ξ j)))
  let ZT := fun j => (T 0).val * LieAlgebra.ad ℂ L (ξ j - P (ξ j))
  have hM : M = Matrix.of fun i j => Q (x * (a j : A), ZN j, ZT j, J (ZT j)) i := by
    ext i j
    let v := fderiv ℝ u 0 (Pi.single j 1)
    obtain ⟨hv,hvN,hvT,hvq⟩ := hvar j
    change fderiv ℝ LQ y v i = _
    rw [show fderiv ℝ LQ y = _ from dQ.fderiv]
    change Q (v.1.1,v.2.1,v.2.2.1,fderiv ℝ q y v) i = _
    rw [show fderiv ℝ q y v = _ from hvq, hv, hvN, hvT]
    rfl
  have hde : LinearMap.det e.toLinearMap = LinearMap.det (K 0).val * Δ := by
    rw [he',map_mul]
  rw [hM,← hde,← hprod]
  exact h

end Langlands.RealReductive
