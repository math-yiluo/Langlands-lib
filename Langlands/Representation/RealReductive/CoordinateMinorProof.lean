import Langlands.Representation.RealReductive.CoordinateMinorStatement
import Mathlib.LinearAlgebra.Matrix.Adjugate

open Module Langlands.LinearAlgebra.WeightedBasis
set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

namespace CoordinateMinor

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {ι : Type w} [Fintype ι] (b : Basis ι K V) (p : ι → Prop) (T : Module.End K V)

private noncomputable def select : Module.End K V := 1 + (T - 1) * proj b p

private theorem select_mem {x : V} (hx : x ∈ supp b p) : select b p T x = T x := by
  rw [select, LinearMap.add_apply, Module.End.one_apply, Module.End.mul_apply, proj_eq_self b hx,
    LinearMap.sub_apply, Module.End.one_apply, add_sub_cancel]

private theorem select_off {j : ι} (hj : ¬p j) : select b p T (b j) = b j := by
  rw [select, LinearMap.add_apply, Module.End.one_apply, Module.End.mul_apply, proj_basis,
    ite_eq_right hj, map_zero, add_zero]

private theorem mul (ht : ∀ y ∈ supp b p, T y ∈ supp b p) (S : Module.End K V) :
    select b p (S * T) = select b p S * select b p T := by
  apply b.ext
  intro j
  rw [Module.End.mul_apply]
  by_cases hj : p j
  · have hm := basis_mem_supp b hj
    rw [select_mem b p _ hm, select_mem b p _ hm, select_mem b p _ (ht _ hm)]; rfl
  · rw [select_off b p _ hj, select_off b p _ hj, select_off b p _ hj]

private theorem extend (ht : ∀ y ∈ supp b p, T y ∈ supp b p) (i : ι) (hi : ¬p i)
    (q : ι → Prop) (hq : ∀ j, q j ↔ p j ∨ j = i) :
    select b q T = select b (· = i) T * select b p T := by
  apply b.ext
  intro j
  rw [Module.End.mul_apply]
  by_cases hj : p j
  · have hm := basis_mem_supp b hj
    rw [select_mem b q _ (basis_mem_supp b ((hq j).mpr (.inl hj))), select_mem b p _ hm]
    have he := proj_eq_zero b (p := (· = i)) (q := p)
      (fun k hk hki => hi (hki ▸ hk)) (ht _ hm)
    rw [select, LinearMap.add_apply, Module.End.one_apply, Module.End.mul_apply, he,
      map_zero, add_zero]
  · rw [select_off b p _ hj]
    by_cases hji : j = i
    · rw [select_mem b q _ (basis_mem_supp b ((hq j).mpr (.inr hji))),
        select_mem b (· = i) _ (basis_mem_supp b hji)]
    · rw [select_off b q _ (mt (hq j).mp (not_or.mpr ⟨hj, hji⟩)), select_off b (· = i) _ hji]

private theorem singleton (i : ι) : LinearMap.det (select b (· = i) T) = b.repr (T (b i)) i := by
  classical
  let c : ι → K := fun j => b.repr (T (b i)) j
  have he : LinearMap.toMatrix b b (select b (· = i) T) = (1 : Matrix ι ι K).updateCol i c := by
    ext j k
    rw [LinearMap.toMatrix_apply]
    by_cases hk : k = i
    · subst k
      rw [Matrix.updateCol_self, select_mem b (· = i) _ (basis_mem_supp b rfl)]
    · rw [Matrix.updateCol_ne hk, select_off b (· = i) _ hk, b.repr_self, Finsupp.single_apply,
        Matrix.one_apply, @eq_comm _ j k]
  rw [← LinearMap.det_toMatrix b, he, ← Matrix.cramer_apply, Matrix.cramer_one]
  rfl

end CoordinateMinor

/-- Factor the map with selected columns and take ambient determinants. -/
theorem coordinateMinor_rules (K : Type u) [Field K] (V : Type v) [AddCommGroup V]
    [Module K V] (ι : Type w) [Fintype ι] : CoordinateMinorStatement K V ι := by
  intro b p T ht
  constructor
  · intro S
    exact (congrArg LinearMap.det (CoordinateMinor.mul b p T ht S)).trans (map_mul _ _ _)
  · intro i hi a ha q hq
    have he := ha i hi
    rw [map_sub, Finsupp.sub_apply, map_smul, Finsupp.smul_apply, b.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one, sub_eq_zero] at he
    change LinearMap.det (CoordinateMinor.select b q T) = _
    rw [CoordinateMinor.extend b p T ht i hi q hq, map_mul, CoordinateMinor.singleton, he]
    rfl

end Langlands.RealReductive
