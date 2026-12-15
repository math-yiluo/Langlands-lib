import Langlands.Representation.RealReductive.AdjointPolynomialGraphStatement
import Langlands.Representation.RealReductive.InnerTypeConnectedProof
import Langlands.Representation.RealReductive.QuadraticTangentProof
import Langlands.Representation.RealReductive.PolynomialLieTangentProof

open Langlands.LinearLieGroup Module Langlands.RealReductive.AdjointEnd
open scoped TensorProduct
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v

attribute [local instance] normedRing normedAlgebra normedAlgebraReal completeSpace
  finiteDimensionalReal
attribute [local instance high] normedSpaceReal
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

open private complexLieInclusion complexLieInclusion_injective complexLieInclusion_lie
  complexAdjoint_intertwines from Langlands.Representation.RealReductive.InnerTypeConnectedProof

namespace AdjointGraph

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G)

local notation "L" => R.complexLieAlgebra
local notation "E" => Module.End ℂ L
local notation "B" => ℂ ⊗[ℝ] A
local notation "j" => (Algebra.TensorProduct.includeRight : A →ₐ[ℝ] B)
local notation "ι" => complexLieInclusion R

private theorem intertwine (g : G) (Y : L) :
    ι ((R.complexAdjointUnits g).val Y) * j (R.toUnits g).val = j (R.toUnits g).val * ι Y := by
  let u := Units.map (RingHom.toMonoidHom (AlgHom.toRingHom j)) (R.toUnits g)
  change ι (R.complexAdjoint g Y) * u.val = u.val * ι Y
  rw [← complexAdjoint_intertwines R g Y]
  exact Units.inv_mul_cancel_right _ u

set_option maxHeartbeats 800000 in
private theorem variation (g : G) (v : A × E) (X : R.lieAlgebra)
    (hX : v.1 = (R.toUnits g).val * (X : A))
    (h : QuadraticTangent (Set.range fun t : G => ((R.toUnits t).val, (R.complexAdjointUnits t).val))
      ((R.toUnits g).val, (R.complexAdjointUnits g).val) v) :
    v.2 = (R.complexAdjointUnits g).val * LieAlgebra.ad ℂ L ((1 : ℂ) ⊗ₜ[ℝ] X) := by
  let x := (R.toUnits g).val
  let a := (R.complexAdjointUnits g).val
  let U := (j).toLinearMap.comp (LinearMap.fst ℝ A E)
  apply LinearMap.ext
  intro Y
  let ev := (LinearMap.applyₗ (R := ℂ) (M₂ := L) Y).restrictScalars ℝ
  let V := ((ι).restrictScalars ℝ).comp (ev.comp (LinearMap.snd ℝ A E))
  have he := h.vector ((LinearMap.mul ℝ B).compl₁₂ V U)
    (-((LinearMap.mulRight ℝ (ι Y)).comp U)) 0 (by
      rintro _ ⟨t, rfl⟩
      change ι ((R.complexAdjointUnits t).val Y) * j (R.toUnits t).val +
        -(j (R.toUnits t).val * ι Y) + 0 = 0
      rw [intertwine, add_neg_cancel, add_zero])
  change ι (v.2 Y) * j x + ι (a Y) * j v.1 + -(j v.1 * ι Y) = 0 at he
  have ht : ι (a Y) * j x = j x * ι Y := intertwine R g Y
  rw [hX, map_mul, ← mul_assoc (ι (a Y)), ht] at he
  apply complexLieInclusion_injective R
  apply (Units.map (RingHom.toMonoidHom (AlgHom.toRingHom j)) (R.toUnits g)).isUnit.mul_left_inj.mp
  change ι (v.2 Y) * j x = ι ((R.complexAdjointUnits g).val ⁅(1 : ℂ) ⊗ₜ[ℝ] X, Y⁆) * j x
  rw [intertwine, complexLieInclusion_lie, mul_sub, ← mul_assoc, ← mul_assoc]
  exact eq_sub_of_add_eq (eq_of_add_neg_eq_zero he)

private theorem scalarPoly {V : Type*} [AddCommGroup V] [Module ℝ V] {f : V → ℝ}
    (h : f ∈ polynomialFunctions V) : HasPolynomialCoordinates f := by
  intro l
  have e : (fun y => l (f y)) = f * (fun _ => l 1) := by
    funext y
    simpa using l.map_smul (f y) 1
  rw [e]
  exact Subalgebra.mul_mem _ h (const_mem_polynomialFunctions _)

private theorem matrixEquations :
    ∃ (m : ℕ) (p : A → Fin m → ℝ), HasPolynomialCoordinates p ∧
      ∀ g : G, p (R.toUnits g).val = 0 ∧ ∀ v, fderiv ℝ p (R.toUnits g).val v = 0 →
        ∃ X : R.lieAlgebra, v = (R.toUnits g).val * (X : A) := by
  classical
  obtain ⟨s, hs, hz, hd⟩ := polynomialLieTangent R
  let e := (Fintype.equivFin s).symm
  let p := fun x : A => fun i => (e i).val x
  have hp (i) := scalarPoly (hs _ (e i).property)
  refine ⟨_, p, HasPolynomialCoordinates.pi hp, ?_⟩
  intro g
  refine ⟨funext fun i => hz g _ (e i).property, ?_⟩
  intro v hv
  have h := (hd g v).mp (by
    intro a ha
    obtain ⟨i, hi⟩ := e.surjective ⟨a, ha⟩
    have he : a = (e i).val := congrArg Subtype.val hi.symm
    rw [he]
    have hpi := hasFDerivAt_pi.mpr fun i =>
      ((hp i).contDiffAt (R.toUnits g).val (n := 1) |>.differentiableAt one_ne_zero).hasFDerivAt
    unfold p at hv
    rw [hpi.fderiv] at hv
    exact congrFun hv i)
  refine ⟨⟨_, h⟩, ?_⟩
  exact (Units.mul_inv_cancel_left (R.toUnits g) v).symm

end AdjointGraph

open AdjointGraph in
set_option maxHeartbeats 800000 in
theorem adjointPolynomialGraph
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : AdjointPolynomialGraphStatement R := by
  let E := Module.End ℂ R.complexLieAlgebra
  obtain ⟨m, p, hp, hp'⟩ := matrixEquations R
  let s := Set.range fun g : G => ((R.toUnits g).val, (R.complexAdjointUnits g).val)
  obtain ⟨n, q, hq, hz, hd⟩ := quadraticTangent (A × E) s
  let f := fun y : A × E => (p y.1, q y)
  refine ⟨m, n, f, (hp.comp (.linear (LinearMap.fst ℝ A E))).pair hq, ?_⟩
  intro g
  let y := ((R.toUnits g).val, (R.complexAdjointUnits g).val)
  refine ⟨Prod.ext (hp' g).1 (hz y ⟨g, rfl⟩), ?_⟩
  intro v hv
  have t := ((hp.contDiffAt y.1 (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
  have u := ((hq.contDiffAt y (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
  have hf : HasFDerivAt f _ y := (t.comp y hasFDerivAt_fst).prodMk u
  change fderiv ℝ f y v = 0 at hv
  rw [hf.fderiv] at hv
  obtain ⟨X, hX⟩ := (hp' g).2 v.1 (congrArg Prod.fst hv)
  exact ⟨X, hX, variation R g v X hX ((hd y v).mp (congrArg Prod.snd hv))⟩

end Langlands.RealReductive
