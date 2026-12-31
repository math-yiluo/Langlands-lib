import Langlands.Analysis.OperatorTraceFiniteCompression
import Mathlib.Topology.Algebra.Module.Multilinear.Basic

/-! Compression by finite-dimensional spaces in the individual factors. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Langlands.Analysis.OperatorIdeals
open scoped Classical InnerProductSpace

namespace Langlands.Stabilization.Ordinary.Spectral

variable {V : Type*} [Fintype V] {H : V → Type*} [∀ v, NormedAddCommGroup (H v)]
  [∀ v, InnerProductSpace ℂ (H v)] {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]

/-- The pure vectors of a completed tensor product, with no ambient product action required. -/
structure PureFamily (H : V → Type*) [∀ v, NormedAddCommGroup (H v)]
    [∀ v, InnerProductSpace ℂ (H v)] (B : Type*) [NormedAddCommGroup B]
    [InnerProductSpace ℂ B] where
  tensor : ContinuousMultilinearMap ℂ H B
  inner_tensor : ∀ y z, ⟪tensor y, tensor z⟫_ℂ = ∏ v, ⟪y v, z v⟫_ℂ
  total : Dense (Submodule.span ℂ (Set.range tensor) : Set B)

namespace PureFamily

variable [DecidableEq V] [∀ v, CompleteSpace (H v)] [CompleteSpace B]
    (p : PureFamily H B) (E : ∀ v, Submodule ℂ (H v)) [∀ v, FiniteDimensional ℂ (E v)]

/-- All partial contractions of `x` along the other coordinates take values in `E`. -/
def Supported (x : B) : Prop :=
  ∀ v y, (p.tensor.toContinuousLinearMap y v).adjoint x ∈ E v

private theorem project (x : B) (hx : p.Supported E x) (y : ∀ v, H v) :
    ⟪x,p.tensor y⟫_ℂ = ⟪x,p.tensor (fun v => ((E v).orthogonalProjectionOnto (y v)).val)⟫_ℂ := by
  let z := fun v => ((E v).orthogonalProjectionOnto (y v)).val
  let a := fun (s : Finset V) (v : V) => if v ∈ s then z v else y v
  have h (s : Finset V) : ⟪x,p.tensor y⟫_ℂ = ⟪x,p.tensor (a s)⟫_ℂ := by
    induction s using Finset.induction_on with
    | empty => simp [a]
    | @insert v s hv ih =>
      rw [ih]
      let t := p.tensor.toContinuousLinearMap (a s) v
      have hu : a (insert v s) = Function.update (a s) v (z v) := by
        funext w
        by_cases hw : w = v
        · subst w; simp [a]
        · simp [a,hw]
      have he : t (y v) = p.tensor (a s) := by
        have hy : y v = a s v := by simp [a,hv]
        change p.tensor (Function.update (a s) v (y v)) = _
        rw [hy, Function.update_eq_self]
      rw [hu, ← he]
      change ⟪x,t (y v)⟫_ℂ = ⟪x,t (z v)⟫_ℂ
      rw [← t.adjoint_inner_left, ← t.adjoint_inner_left]
      exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left
        (⟨t.adjoint x,hx v (a s)⟩ : E v) (y v)).symm
  simpa only [a, Finset.mem_univ, ite_true] using h Finset.univ

variable {I : V → Type*} [∀ v, Fintype (I v)] (e : ∀ v, OrthonormalBasis (I v) ℂ (E v))

def grid (j : ∀ v, I v) : B := p.tensor fun v => (e v (j v)).val

theorem expansion (x : B) (hx : p.Supported E x) :
    x = ∑ j, ⟪p.grid E e j,x⟫_ℂ • p.grid E e j := by
  have inj : Function.Injective (innerSL ℂ (E := B)) := by
    intro a b h
    exact ext_inner_right ℂ fun y => DFunLike.congr_fun h y
  apply inj
  refine ContinuousLinearMap.ext_on p.total ?_
  rintro _ ⟨y,rfl⟩
  simp only [innerSL_apply_apply]
  rw [p.project E x hx y]
  let z := fun v (i : I v) => ⟪(e v i).val,y v⟫_ℂ • (e v i).val
  have hp (v : V) : ((E v).orthogonalProjectionOnto (y v)).val = ∑ i, z v i := by
    rw [(e v).orthogonalProjectionOnto_apply_eq_sum]
    exact map_sum (E v).subtype _ _
  simp_rw [hp]
  rw [p.tensor.map_sum z, inner_sum, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_left, inner_conj_symm]
  dsimp only [z,grid]
  rw [p.tensor.map_smul_univ, inner_smul_right, p.inner_tensor, mul_comm]

omit [DecidableEq V] in
private theorem trace_expansion {J : Type*} [Fintype J] (T : B →L[ℂ] B) (u : J → B)
    (h : ∀ x, T x = ∑ j, ⟪u j,T x⟫_ℂ • u j) :
    IsTraceClass T ∧ operatorTrace T = ∑ j, ⟪u j,T (u j)⟫_ℂ := by
  let i : EuclideanSpace ℂ J →L[ℂ] B := ∑ j, (EuclideanSpace.proj j).smulRight (u j)
  let q := (EuclideanSpace.equiv J ℂ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => (innerSL ℂ (u j)).comp T)
  have hi (a : EuclideanSpace ℂ J) : i a = ∑ j, a j • u j := by simp [i]
  have he : T = i.comp q := by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [h x, ContinuousLinearMap.comp_apply, hi]
    rfl
  obtain ⟨hc,ht⟩ := operatorTrace_finite_compression i q
  refine ⟨he.symm ▸ hc,(congrArg operatorTrace he).trans (ht.trans ?_)⟩
  rw [operatorTrace_eq_sum_diagonal (EuclideanSpace.basisFun J ℂ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one, one_mul,
    ContinuousLinearMap.comp_apply, hi]
  simp only [EuclideanSpace.single, PiLp.single_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- Diagonal formula for any bounded operator satisfying the local image bounds. -/
theorem trace (T : B →L[ℂ] B) (h : ∀ x, p.Supported E (T x)) :
    IsTraceClass T ∧ operatorTrace T = ∑ j, ⟪p.grid E e j,T (p.grid E e j)⟫_ℂ :=
  trace_expansion T (p.grid E e) fun x => p.expansion E e (T x) (h x)

end PureFamily
end Langlands.Stabilization.Ordinary.Spectral
