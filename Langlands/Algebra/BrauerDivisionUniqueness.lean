import Langlands.Algebra.BrauerGroup
import Langlands.Algebra.CentralSimpleCorner
import Langlands.ClassFieldTheory.Local.LocalDivisionSplittingDegree
import Mathlib.Algebra.GroupWithZero.Idempotent

/-! # Uniqueness of division representatives of Brauer classes -/

noncomputable section

universe u

namespace Langlands.Brauer

variable {K : Type u} [Field K]

private theorem diagonalIdempotent {ι D : Type*} [Fintype ι] [DecidableEq ι] [Ring D] (i : ι) :
    IsIdempotentElem (Matrix.single i i (1 : D)) := by
  change Matrix.single i i (1 : D) * Matrix.single i i 1 = Matrix.single i i 1
  rw [Matrix.single_mul_single_same, one_mul]

private def diagonalCornerEquiv {ι D : Type*} [Fintype ι] [DecidableEq ι] [Ring D]
    [Algebra K D] (i : ι) : D ≃ₐ[K] (diagonalIdempotent (D := D) i).Corner :=
  AlgEquiv.ofRingEquiv (f := {
    toFun := fun d => ⟨Matrix.single i i d, (Subsemigroup.mem_corner_iff
      (diagonalIdempotent i)).mpr ⟨by simp, by simp⟩⟩
    invFun := fun x => x.1 i i
    left_inv := fun d => Matrix.single_apply_same i i d
    right_inv := fun x => Subtype.ext (by
      have hx := (Subsemigroup.mem_corner_iff (diagonalIdempotent i)).mp x.2
      calc
        Matrix.single i i (x.1 i i) =
            Matrix.single i i 1 * x.1 * Matrix.single i i 1 := by simp
        _ = x.1 := by rw [hx.1, hx.2])
    map_add' := fun a b => Subtype.ext (Matrix.single_add i i a b)
    map_mul' := fun a b => Subtype.ext (by
      change Matrix.single i i (a * b) = Matrix.single i i a * Matrix.single i i b
      rw [Matrix.single_mul_single_same]) })
    (by
      intro c
      apply (cornerInclusion_injective (K := K) (diagonalIdempotent i))
      rw [cornerInclusion_algebraMap]
      change Matrix.single i i (algebraMap K D c) = c • Matrix.single i i (1 : D)
      rw [Matrix.smul_single, Algebra.algebraMap_eq_smul_one])

private def cornerCongr {A B : Type*} [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    (e : A ≃ₐ[K] B) {a : A} (ha : IsIdempotentElem a) :
    ha.Corner ≃ₐ[K] (ha.map e).Corner :=
  AlgEquiv.ofRingEquiv (f := {
    toFun := fun x => ⟨e x.1, (Subsemigroup.mem_corner_iff (ha.map e)).mpr (by
      obtain ⟨hl, hr⟩ := (Subsemigroup.mem_corner_iff ha).mp x.2
      simp only [← map_mul, hl, hr, and_self])⟩
    invFun := fun y => ⟨e.symm y.1, (Subsemigroup.mem_corner_iff ha).mpr (by
      obtain ⟨hl, hr⟩ := (Subsemigroup.mem_corner_iff (ha.map e)).mp y.2
      exact ⟨e.injective (by rw [map_mul, e.apply_symm_apply, hl]),
        e.injective (by rw [map_mul, e.apply_symm_apply, hr])⟩)⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
    right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
    map_add' := fun x y => Subtype.ext (map_add e x.1 y.1)
    map_mul' := fun x y => Subtype.ext (map_mul e x.1 y.1) })
    (by
      intro c
      apply (cornerInclusion_injective (K := K) (ha.map e))
      rw [cornerInclusion_algebraMap]
      change e (cornerInclusion K ha (algebraMap K ha.Corner c)) = c • e a
      rw [cornerInclusion_algebraMap, map_smul])

private theorem isSimpleModule_cornerLeftIdeal {A D : Type*} [Ring A] [Algebra K A]
    [IsSemisimpleRing A] [DivisionRing D] [Algebra K D] {a : A} (ha : IsIdempotentElem a)
    (hne : a ≠ 0) (e : ha.Corner ≃ₐ[K] D) : IsSimpleModule A (cornerLeftIdeal a) := by
  let I := cornerLeftIdeal a
  let hEnd := (cornerEndEquiv (K := K) ha).trans e.op
  have : IsSemisimpleModule A I :=
    IsSemisimpleModule.of_injective I.subtype Subtype.val_injective
  have : Nontrivial I := ⟨⟨cornerGenerator ha, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
  refine (isSimpleModule_iff A I).mpr ⟨fun P => ?_⟩
  obtain ⟨Q, hPQ⟩ := exists_isCompl P
  let p := P.projection Q hPQ
  have hp : IsIdempotentElem p := P.isIdempotentElem_projection hPQ
  have hr : LinearMap.range p = P := P.range_projection hPQ
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (hp.map hEnd) with h0 | h1
  · have h : p = 0 := hEnd.injective (h0.trans (map_zero hEnd).symm)
    left
    rw [h, LinearMap.range_zero] at hr
    exact hr.symm
  · have h : p = 1 := hEnd.injective (h1.trans (map_one hEnd).symm)
    right
    rw [h, Module.End.one_eq_id, LinearMap.range_id] at hr
    exact hr.symm

/-- If two nonempty full matrix algebras over division rings are isomorphic,
their coefficient division algebras are isomorphic over the base field. -/
theorem nonempty_algEquiv_of_matrix_division {D E : Type u} [DivisionRing D] [DivisionRing E]
    [Algebra K D] [Algebra K E] [FiniteDimensional K E] {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (f : Matrix (Fin m) (Fin m) D ≃ₐ[K] Matrix (Fin n) (Fin n) E) :
    Nonempty (D ≃ₐ[K] E) := by
  let i : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  let j : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  let A := Matrix (Fin n) (Fin n) E
  let I := cornerLeftIdeal (f (Matrix.single i i 1))
  let J := cornerLeftIdeal (Matrix.single j j (1 : E))
  let hi := (diagonalIdempotent (D := D) i).map f
  let hj := diagonalIdempotent (D := E) j
  let ei := (diagonalCornerEquiv (K := K) (D := D) i).trans
    (cornerCongr f (diagonalIdempotent i))
  let ej := diagonalCornerEquiv (K := K) (D := E) j
  have hi0 : f (Matrix.single i i 1) ≠ 0 := by
    intro h
    have hz := f.injective (h.trans (map_zero f).symm)
    exact (one_ne_zero (α := D))
      (by simpa using congrArg (fun M : Matrix (Fin m) (Fin m) D => M i i) hz)
  have hj0 : Matrix.single j j (1 : E) ≠ 0 := by
    intro h
    exact (one_ne_zero (α := E)) (by simpa using congrArg (fun M : A => M j j) h)
  let : Nonempty (Fin n) := ⟨j⟩
  let : IsArtinianRing A := IsArtinianRing.of_finite K A
  let : IsSimpleModule A I := isSimpleModule_cornerLeftIdeal hi hi0 ei.symm
  let : IsSimpleModule A J := isSimpleModule_cornerLeftIdeal hj hj0 ej.symm
  obtain ⟨e⟩ := IsSimpleRing.isIsotypic A A J I
  let hc := (cornerEndEquiv (K := K) hi).symm.trans
    ((e.conjAlgEquiv K).trans (cornerEndEquiv (K := K) hj))
  exact ⟨ei.trans ((AlgEquiv.opOp K hi.Corner).trans
    (hc.op.trans ((AlgEquiv.opOp K hj.Corner).symm.trans ej.symm)))⟩

open Langlands.CentralDivision in
/-- Central division representatives of the same Brauer class are
isomorphic over the base field. -/
theorem nonempty_algEquiv_of_divisionClass_eq (D E : Type u) [DivisionRing D] [DivisionRing E]
    [Algebra K D] [Algebra K E] [FiniteDimensional K D] [FiniteDimensional K E]
    [Algebra.IsCentral K D] [Algebra.IsCentral K E]
    (h : classOf (divisionAlgebraCSA K D) = classOf (divisionAlgebraCSA K E)) :
    Nonempty (D ≃ₐ[K] E) := by
  obtain ⟨m, n, hm, hn, ⟨f⟩⟩ := (classOf_eq_iff _ _).mp h
  exact nonempty_algEquiv_of_matrix_division hm hn f

end Langlands.Brauer
