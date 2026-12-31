import Langlands.Representation.RealReductive.ComplexCompactCartan
import Langlands.Representation.RealReductive.DiagonalRestriction
import Langlands.Representation.RealReductive.ComplexifiedPositiveAdjointForm
import Langlands.Representation.RealReductive.ParabolicEvaluation
import Langlands.Representation.RealReductive.VoganPrincipalEstimate

/-! # Compact and split directions of an inducing Cartan -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.ParabolicPair
open Langlands.Algebra.HarishChandra VoganLieResolution Zuckerman
open Langlands.Algebra.LieCentralRadical (baseChangeHom)
open Langlands.Algebra.IsPositiveAdjointForm (one_tmul_re_add_I_tmul_im reTensor imTensor)
open scoped TensorProduct
variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type*} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {P : ParabolicPair R}

/-- A split Cartan of the complexification presented as the complexification
of the direct sum of the split part with a compact Cartan of the zero Levi. -/
structure CompactInducingCartan (P : ParabolicPair R) where
  T : LieSubalgebra ℝ P.zeroLevi.lieAlgebra
  U : LieSubalgebra ℝ R.lieAlgebra
  e : (P.splitPart × T) ≃ₗ[ℝ] U
  incl : ∀ (a : P.splitPart) (t : T), ((e (a,t)).val : A) = (a : A) + (t.val : A)
  compact : ∀ t : T, t.val ∈ P.zeroLevi.realKAlgebra
  split : IsSplitCartan (baseChangeHom (K := ℂ) U.incl).range

namespace CompactInducingCartan
variable (D : CompactInducingCartan P)
local notation "L" => R.complexLieAlgebra
local notation "j" => P.zeroLeviLieMap Langlands.RealReductive.zeroLeviLieAlgebra

/-- Ambient complex Cartan. -/
abbrev K := (baseChangeHom (K := ℂ) D.U.incl).range

/-- Intersection with the complexified compact algebra. -/
abbrev H := D.K.comap R.kAlgebra.incl

/-- The real Cartan generators in the ambient complex Cartan. -/
def gen (a : P.splitPart) (t : D.T) : D.K :=
  (baseChangeHom (K := ℂ) D.U.incl).rangeRestrict (1 ⊗ₜ[ℝ] D.e (a,t))

theorem gen_val (a : P.splitPart) (t : D.T) :
    (D.gen a t).val = (1 : ℂ) ⊗ₜ[ℝ] (D.e (a,t)).val := rfl

theorem gen_split (a : P.splitPart) :
    (D.gen a 0).val = (1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap a := by
  have h : (D.e (a,0)).val = P.splitLieMap a := by
    apply Subtype.ext
    rw [D.incl]
    exact add_zero _
  rw [D.gen_val,h]

theorem gen_compact (t : D.T) : (D.gen 0 t).val = (1 : ℂ) ⊗ₜ[ℝ] j t := by
  have h : (D.e (0,t)).val = j t := by
    apply Subtype.ext
    rw [D.incl]
    exact zero_add _
  rw [D.gen_val,h]

private theorem gen_sum (a : P.splitPart) (t : D.T) :
    (1 : ℂ) ⊗ₜ[ℝ] (D.e (a,t)).val = (D.gen a 0).val + (D.gen 0 t).val := by
  rw [D.gen_val, D.gen_val, ← TensorProduct.tmul_add]
  congr 1
  exact congrArg Subtype.val (show D.e (a,t) = D.e (a,0) + D.e (0,t) by rw [← map_add]; simp)

theorem exists_parts (x : D.K) :
    ∃ (a b : P.splitPart) (s t : D.T), x.val = (D.gen a 0).val + (D.gen 0 s).val +
      Complex.I • ((D.gen b 0).val + (D.gen 0 t).val) := by
  obtain ⟨w, hw⟩ := x.property
  obtain ⟨⟨a,s⟩,hs⟩ := D.e.surjective (reTensor D.U w)
  obtain ⟨⟨b,t⟩,ht⟩ := D.e.surjective (imTensor D.U w)
  refine ⟨a,b,s,t,?_⟩
  rw [← hw]
  have he := one_tmul_re_add_I_tmul_im w
  rw [← hs, ← ht] at he
  rw [← he, map_add, ← D.gen_sum, ← D.gen_sum]
  change _ + Complex.I ⊗ₜ[ℝ] (D.e (b,t)).val = _
  rw [TensorProduct.tmul_eq_smul_one_tmul Complex.I]
  rfl

private theorem theta_split (a : P.splitPart) :
    R.complexLieCartan (D.gen a 0).val = -(D.gen a 0).val := by
  have h : R.lieCartan (P.splitLieMap a) = -P.splitLieMap a :=
    R.mem_pSpace_iff_lieCartan.mp (R.mem_pSpace.mpr (P.dagger_eq _ a.2))
  rw [D.gen_split, R.complexLieCartan_tmul, h, TensorProduct.tmul_neg]

private theorem theta_compact (s : D.T) :
    R.complexLieCartan (D.gen 0 s).val = (D.gen 0 s).val := by
  have h : R.lieCartan (j s) = j s := by
    exact Subtype.ext (congrArg (fun z : P.zeroLevi.lieAlgebra => (z : A)) (P.zeroLevi.mem_realKAlgebra_iff_lieCartan.mp (D.compact s)))
  rw [D.gen_compact, R.complexLieCartan_tmul,h]

private theorem conj_gen (a : P.splitPart) (s : D.T) :
    R.complexLieConj (D.gen a s).val = (D.gen a s).val := by
  rw [D.gen_val, R.complexLieConj_tmul,map_one]

theorem theta_mem (x : L) (hx : x ∈ D.K) : R.complexLieCartan x ∈ D.K := by
  obtain ⟨a,b,s,t,h⟩ := D.exists_parts ⟨x,hx⟩
  change x = _ at h
  rw [h,map_add,map_add,map_smul,map_add,D.theta_split,D.theta_split,D.theta_compact,D.theta_compact]
  exact D.K.add_mem (D.K.add_mem (D.K.neg_mem (D.gen a 0).2) (D.gen 0 s).2)
    (D.K.smul_mem _ (D.K.add_mem (D.K.neg_mem (D.gen b 0).2) (D.gen 0 t).2))

theorem compactConj_mem (u : D.H) : compactConj R u.val ∈ D.H := by
  change R.complexLieConj u.val.val ∈ D.K
  obtain ⟨a,b,s,t,h⟩ := D.exists_parts ⟨u.val.val,u.2⟩
  change u.val.val = _ at h
  rw [h,map_add,map_add,R.complexLieConj_smul,map_add,D.conj_gen,D.conj_gen,D.conj_gen,D.conj_gen]
  exact D.K.add_mem (D.K.add_mem (D.gen a 0).2 (D.gen 0 s).2)
    (D.K.smul_mem _ (D.K.add_mem (D.gen b 0).2 (D.gen 0 t).2))

theorem exists_fixed_parts (x : D.K) (hx : x.val ∈ R.kAlgebra) :
    ∃ s t : D.T, x = D.gen 0 s + Complex.I • D.gen 0 t := by
  obtain ⟨a,b,s,t,h⟩ := D.exists_parts x
  refine ⟨s,t,Subtype.ext ?_⟩
  have he := R.mem_kAlgebra_iff_complexLieCartan.mp hx
  rw [h,map_add,map_add,map_smul,map_add,D.theta_split,D.theta_split,
    D.theta_compact,D.theta_compact] at he
  change x.val = (D.gen 0 s).val + Complex.I • (D.gen 0 t).val
  rw [h]
  linear_combination (norm := module) (-1/2 : ℂ) • he

theorem exists_split (x : D.K) (hr : R.complexLieConj x.val = x.val)
    (hp : R.complexLieCartan x.val = -x.val) : ∃ a, x = D.gen a 0 := by
  obtain ⟨a,b,s,t,h⟩ := D.exists_parts x
  rw [h,map_add,map_add,R.complexLieConj_smul,map_add,D.conj_gen,D.conj_gen,D.conj_gen,
    D.conj_gen,Complex.conj_I] at hr
  have he : x.val = (D.gen a 0).val + (D.gen 0 s).val := by
    rw [h]
    linear_combination (norm := module) (-1/2 : ℂ) • hr
  rw [he,map_add,D.theta_split,D.theta_compact] at hp
  refine ⟨a,Subtype.ext ?_⟩
  rw [he]
  linear_combination (norm := module) (1/2 : ℂ) • hp

variable (C : R.CompatibleComplexStructure)

/-- Compact diagonal coordinates for the inducing Cartan. -/
def diagonal : DiagonalCartan R.kAlgebra.incl D.H D.K :=
  C.diagonalCartan D.split D.theta_mem

include C in
theorem compact_split : IsSplitCartan D.H :=
  C.compact_isSplitCartan D.split D.theta_mem

theorem anti_imaginary (Λ : Module.Dual ℂ D.K) (h : ∀ a, (Λ (D.gen a 0)).re = 0)
    (u : D.H) (hu : compactConj R u.val = -u.val) :
    (Λ ((D.diagonal C).T.symm (u,-u))).re = 0 := by
  have he : ((D.diagonal C).T.symm (u,-u)).val = C.swap u.val.val :=
    C.diagonalCartan_anti D.split D.theta_mem u
  have hr : R.complexLieConj u.val.val = -u.val.val :=
    congrArg (fun y : R.kAlgebra => y.val) hu
  obtain ⟨a,ha⟩ := D.exists_split ((D.diagonal C).T.symm (u,-u))
    (by rw [he,C.conj_swap,hr,map_neg,neg_neg])
    (by rw [he,C.cartan_swap,R.mem_kAlgebra_iff_complexLieCartan.mp u.val.2])
  rw [ha]
  exact h a

end CompactInducingCartan
end Langlands.RealReductive.ParabolicPair
