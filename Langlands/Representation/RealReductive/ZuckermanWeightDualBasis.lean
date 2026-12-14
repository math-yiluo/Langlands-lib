import Langlands.Representation.RealReductive.ZuckermanCochainLevels

/-! # Dual bases for pairings with finite weight blocks -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean Langlands.Algebra.HarishChandra Module
open scoped ComplexConjugate

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V I : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} {t : LieSubalgebra ℂ L}
  (b : Basis I ℂ V) (w : I → t →ₗ[ℂ] ℂ)
  (hb : ∀ i (X : t), π (X : L) (b i) = w i X • b i)
  (hf : ∀ χ : t →ₗ[ℂ] ℂ, FiniteDimensional ℂ (lieHomWeightSpace π χ))
  (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (hi : Function.Injective B)
  (ho : ∀ i j, B (b i) (b j) ≠ 0 → w i = w j)

/-- The matrix of a sesquilinear form, restricted in each column to indices of
that weight. The weight spaces are finite even when the whole module is infinite. -/
def weightGram : Module.End ℂ V := by
  classical
  letI (χ : t →ₗ[ℂ] ℂ) := hf χ
  letI (χ : t →ₗ[ℂ] ℂ) := finite_fibre_of_finite_weight b w hb χ
  exact b.constr ℂ fun i => ∑ j ∈ ((Set.finite_coe_iff.mp
    (show Finite {j // w j = w i} from inferInstance)) : Set.Finite {j | w j = w i}).toFinset, B (b i) (b j) • b j

include ho in
theorem weightGram_coord (x : V) (j : I) :
    b.coord j (weightGram b w hb hf B x) = B x (b j) := by
  classical
  let f : V →ₗ[ℂ] ℂ := {
    toFun := fun y => B y (b j)
    map_add' := by intros; simp
    map_smul' := by intros; simp }
  have he : (b.coord j).comp (weightGram b w hb hf B) = f := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, weightGram, Basis.constr_basis, map_sum]
    change _ = B (b i) (b j)
    simp only [map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq]
    split
    · rfl
    · exact (not_ne_iff.mp fun h => ‹w j ≠ w i› (ho i j h).symm).symm
  exact LinearMap.congr_fun he x

include hi ho in
theorem weightGram_injective : Function.Injective (weightGram b w hb hf B) := by
  intro x y he
  apply hi
  apply b.ext
  intro j
  rw [← weightGram_coord b w hb hf B ho, he, weightGram_coord b w hb hf B ho]

private theorem weightGram_comm (X : t) (x : V) :
    weightGram b w hb hf B (π (X : L) x) = π (X : L) (weightGram b w hb hf B x) := by
  let T := weightGram b w hb hf B
  have he : T.comp (π (X : L)) = (π (X : L)).comp T := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, hb, map_smul, T, weightGram, Basis.constr_basis,
      map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have heq : w j = w i := by simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hj
    rw [heq, smul_comm]
  exact LinearMap.congr_fun he x

include hi ho in
theorem weightGram_bijective : Function.Bijective (weightGram b w hb hf B) := by
  let T := weightGram b w hb hf B
  have hinj := weightGram_injective b w hb hf B hi ho
  refine ⟨hinj, LinearMap.range_eq_top.mp ?_⟩
  apply top_unique
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  let S := lieHomWeightSpace π (w i)
  have hS : ∀ x ∈ S, T x ∈ S := by
    intro x hx
    apply mem_lieHomWeightSpace.mpr
    intro X
    rw [show T = weightGram b w hb hf B from rfl, ← weightGram_comm b w hb hf B X x,
      mem_lieHomWeightSpace.mp hx X, map_smul]
  let : FiniteDimensional ℂ S := hf _
  have hsurj := LinearMap.surjective_of_injective (f := T.restrict hS)
    (fun x y h => Subtype.ext (hinj (congrArg Subtype.val h)))
  obtain ⟨x, hx⟩ := hsurj ⟨b i, mem_lieHomWeightSpace.mpr (hb i)⟩
  exact ⟨x.val, congrArg Subtype.val hx⟩

include hi ho hb hf in
/-- The basis dual to `b` for a nondegenerate pairing with orthogonal weight
spaces has the same weights. Adjoint operators have transposed supports. -/
theorem exists_weightDualBasis :
    ∃ c : Basis I ℂ V, (∀ i (X : t), π (X : L) (c i) = w i X • c i) ∧
      (∀ j x, c.coord j x = B x (b j)) ∧
      ∀ a d : Module.End ℂ V, (∀ x y, B (a x) y = -B x (d y)) →
        ∀ i j, c.coord i (a (c j)) ≠ 0 ↔ b.coord j (d (b i)) ≠ 0 := by
  classical
  let e := LinearEquiv.ofBijective _ (weightGram_bijective b w hb hf B hi ho)
  let c := b.map e.symm
  have he (i : I) : e (c i) = b i := by simp [c]
  have hc (j : I) (x : V) : c.coord j x = B x (b j) := by
    change b.coord j (weightGram b w hb hf B x) = _
    exact weightGram_coord b w hb hf B ho x j
  refine ⟨c, ?_, hc, ?_⟩
  · intro i X
    apply e.injective
    have hcomm : e (π (X : L) (c i)) = π (X : L) (e (c i)) :=
      weightGram_comm b w hb hf B X _
    rw [hcomm, map_smul, he, hb]
  · intro a d ha i j
    have hrepr : B (c j) = (starRingEnd ℂ).toSemilinearMap.comp (b.coord j) := by
      apply b.ext
      intro k
      rw [← hc]
      simp [Basis.coord_apply, Finsupp.single_apply, eq_comm]
    rw [hc, ha, neg_ne_zero, hrepr]
    simp

end Langlands.RealReductive.Zuckerman
