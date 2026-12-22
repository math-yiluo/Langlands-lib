import Langlands.Endoscopy.Weighted.DiagonalChart
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.SetTheory.Cardinal.NatCard

/-! # Successive root extensions of the affine line -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalChart
open Polynomial AdjoinRoot

universe u v
variable {K : Type u} [Field K] {ι : Type v} (D : DiagonalChart K ι) (n : ℕ)

/-- Projection to the affine line with parameter `t`. -/
def projection : K[X] →ₐ[K] D.Coord n := aeval (D.t n)

@[simp] theorem projection_X : D.projection n X = D.t n := aeval_X _

/-- If no roots are imposed, the projection is an isomorphism. -/
def emptyEquiv [IsEmpty ι] : K[X] ≃ₐ[K] D.Coord n :=
  AlgEquiv.ofAlgHom (D.projection n) (D.lift n X (fun _ => 0) (fun i => isEmptyElim i))
    (D.hom_ext n (by simp) (fun i => isEmptyElim i)) (Polynomial.algHom_ext (by simp))

variable (i : ι)

/-- Delete one equation and its root coordinate. -/
def erase : DiagonalChart K {j // j ≠ i} where
  a j := D.a j
  b j := D.b j
  ne j := D.ne j
  separate _ _ h := D.separate (mt Subtype.ext h)

/-- Forget one root on points. -/
def forget : (D.erase i).Coord n →ₐ[K] D.Coord n :=
  (D.erase i).lift n (D.t n) (fun j => D.z n j.val) (fun j => D.z_pow n j.val)

@[simp] theorem forget_t : D.forget n i ((D.erase i).t n) = D.t n := by
  exact (D.erase i).lift_t n (D.t n) (fun j => D.z n j.val) (fun j => D.z_pow n j.val)

@[simp] theorem forget_z (j : {j // j ≠ i}) : D.forget n i ((D.erase i).z n j) = D.z n j := by
  exact (D.erase i).lift_z n (D.t n) (fun j => D.z n j.val) (fun j => D.z_pow n j.val) j

/-- The monic equation reintroducing the deleted coordinate. -/
def stepPoly : ((D.erase i).Coord n)[X] :=
  X ^ n - C (D.rhs n ((D.erase i).t n) i)

theorem stepPoly_monic (hn : 0 < n) : (D.stepPoly n i).Monic :=
  monic_X_pow_sub_C _ hn.ne'

private def adjoinMap : AdjoinRoot (D.stepPoly n i) →ₐ[K] D.Coord n :=
  liftAlgHom _ (D.forget n i) (D.z n i) (by
    rw [stepPoly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero, z_pow]
    simp [rhs])

private def stepBase := ofAlgHom K (D.stepPoly n i)

open Classical in
private def stepCoord (j : ι) : AdjoinRoot (D.stepPoly n i) :=
  if h : j ≠ i then D.stepBase n i ((D.erase i).z n ⟨j, h⟩) else root _

private theorem stepCoord_eq : D.stepCoord n i i = root _ := by simp [stepCoord]

private theorem stepCoord_ne (j : {j // j ≠ i}) :
    D.stepCoord n i j.val = D.stepBase n i ((D.erase i).z n j) := by simp [stepCoord, j.property]

private def unadjoinMap : D.Coord n →ₐ[K] AdjoinRoot (D.stepPoly n i) :=
  D.lift n (D.stepBase n i ((D.erase i).t n)) (D.stepCoord n i) (by
    intro j
    by_cases h : j = i
    · subst j
      rw [stepCoord_eq]
      have he := eval₂_root (D.stepPoly n i)
      unfold stepPoly at he
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at he
      refine he.trans ?_
      change D.stepBase n i (D.rhs n ((D.erase i).t n) i) = _
      simp [rhs]
    · rw [D.stepCoord_ne n i ⟨j, h⟩, ← map_pow, z_pow]
      rw [rhs, map_add, map_mul, map_pow, AlgHom.commutes, AlgHom.commutes]
      rfl)

private theorem adjoin_base (x) :
    D.adjoinMap n i (D.stepBase n i x) = D.forget n i x := by
  exact liftAlgHom_of _ _ _ _ _

private theorem unadjoin_forget : (D.unadjoinMap n i).comp (D.forget n i) = D.stepBase n i := by
  apply (D.erase i).hom_ext n
  · simp [unadjoinMap]
  · intro j
    simp [unadjoinMap, stepCoord_ne]

/-- The whole chart is obtained by adjoining one more root to the smaller chart. -/
def stepEquiv : AdjoinRoot (D.stepPoly n i) ≃ₐ[K] D.Coord n :=
  AlgEquiv.ofAlgHom (D.adjoinMap n i) (D.unadjoinMap n i) (by
    apply D.hom_ext n
    · simp [unadjoinMap, adjoin_base]
    · intro j
      rw [AlgHom.comp_apply, unadjoinMap, lift_z, AlgHom.id_apply]
      by_cases h : j = i
      · subst j
        rw [stepCoord_eq, adjoinMap, liftAlgHom_root]
      · rw [D.stepCoord_ne n i ⟨j, h⟩, adjoin_base, forget_z]) (by
    apply AdjoinRoot.algHom_ext'
    · apply AlgHom.ext
      intro x
      change D.unadjoinMap n i (D.adjoinMap n i (D.stepBase n i x)) = D.stepBase n i x
      rw [adjoin_base, ← AlgHom.comp_apply, unadjoin_forget]
    · simp [adjoinMap, unadjoinMap, stepCoord_eq])

theorem stepEquiv_of (x) : D.stepEquiv n i (of _ x) = D.forget n i x := D.adjoin_base n i x

theorem projection_eq : D.projection n = (D.forget n i).comp ((D.erase i).projection n) :=
  Polynomial.algHom_ext (by simp)

theorem finite_forget (hn : 0 < n) : (D.forget n i).Finite := by
  have h : (algebraMap ((D.erase i).Coord n) (AdjoinRoot (D.stepPoly n i))).Finite :=
    RingHom.finite_algebraMap.mpr (D.stepPoly_monic n i hn).finite_adjoinRoot
  have he : (D.forget n i).toRingHom = (D.stepEquiv n i).toRingEquiv.toRingHom.comp
      (algebraMap ((D.erase i).Coord n) (AdjoinRoot (D.stepPoly n i))) :=
    RingHom.ext fun x => (D.stepEquiv_of n i x).symm
  rw [AlgHom.Finite, he]
  exact (D.stepEquiv n i).toRingEquiv.finite.comp h

theorem finite_projection {ι : Type v} (D : DiagonalChart K ι) (n : ℕ) [Finite ι]
    (hn : 0 < n) : (D.projection n).Finite := by
  by_cases h : Nonempty ι
  · obtain ⟨j⟩ := h
    rw [D.projection_eq n j]
    exact (D.finite_forget n j hn).comp ((D.erase j).finite_projection n hn)
  · let _ : IsEmpty ι := not_nonempty_iff.mp h
    exact (D.emptyEquiv n).toRingEquiv.finite
termination_by Nat.card ι
decreasing_by exact Finite.card_subtype_lt (x := j) (fun hj => hj rfl)

theorem injective_forget [Nontrivial ((D.erase i).Coord n)] (hn : 0 < n) :
    Function.Injective (D.forget n i) := by
  have hd : 0 < (D.stepPoly n i).degree := by
    rw [stepPoly, degree_X_pow_sub_C hn]
    exact_mod_cast hn
  intro x y he
  rw [← stepEquiv_of, ← stepEquiv_of] at he
  exact of.injective_of_monic_of_degree_pos (D.stepPoly_monic n i hn) hd
    ((D.stepEquiv n i).injective he)

theorem injective_projection {ι : Type v} (D : DiagonalChart K ι) (n : ℕ) [Finite ι]
    (hn : 0 < n) : Function.Injective (D.projection n) := by
  by_cases h : Nonempty ι
  · obtain ⟨j⟩ := h
    have h' := (D.erase j).injective_projection n hn
    have : Nontrivial ((D.erase j).Coord n) := ⟨⟨_, _, h'.ne zero_ne_one⟩⟩
    rw [D.projection_eq n j]
    exact (D.injective_forget n j hn).comp h'
  · let _ : IsEmpty ι := not_nonempty_iff.mp h
    exact (D.emptyEquiv n).injective
termination_by Nat.card ι
decreasing_by exact Finite.card_subtype_lt (x := j) (fun hj => hj rfl)

end Langlands.Endoscopy.Weighted.DiagonalChart
