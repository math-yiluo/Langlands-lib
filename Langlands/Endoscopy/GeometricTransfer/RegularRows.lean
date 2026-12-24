import Langlands.Endoscopy.GeometricTransfer.RealCuspInversion

/-! # Forward transfer on an enumerated regular fibre -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy
open SimultaneousTransfer

universe u v w t r
namespace SimultaneousTransfer.Matching
variable {A B : Tests.{u,v}} (m : Matching A B)
  {I : Type t} {J : Type r} [Fintype I] [Fintype J]

/-- The columns list all the nonzero coefficients of this matching row once,
with the normalization of the specified finite block. -/
def Enumerates (δ : m.regular) (p : I → A.Index) (M : FiniteBlock I J) (j : J) : Prop :=
  Function.Injective p ∧ ↑(m.coeff δ).support ⊆ Set.range p ∧
    ∀ i, m.coeff δ (p i) = M.coeff j i

variable {m} {δ : m.regular} {p : I → A.Index} {M : FiniteBlock I J} {j : J}

theorem Enumerates.coeff_eq (h : m.Enumerates δ p M j) :
    m.coeff δ = ∑ i, Finsupp.single (p i) (M.coeff j i) := by
  classical
  ext a
  rw [Finsupp.finsetSum_apply]
  by_cases ha : a ∈ Set.range p
  · obtain ⟨k, rfl⟩ := ha
    rw [Finset.sum_eq_single k, Finsupp.single_eq_same, h.2.2 k]
    · intro i _ hik
      exact Finsupp.single_eq_of_ne (h.1.ne hik.symm)
    · exact fun hk => False.elim (hk (Finset.mem_univ k))
  · have h0 : m.coeff δ a = 0 := by
      by_contra hne
      exact ha (h.2.1 (Finsupp.mem_support_iff.mpr hne))
    rw [h0]
    symm
    exact Finset.sum_eq_zero fun i _ =>
      Finsupp.single_eq_of_ne (show a ≠ p i from fun he => ha ⟨i, he.symm⟩)

theorem Enumerates.row (h : m.Enumerates δ p M j) (f : A.Test) :
    m.row δ f = M.forward (fun i => A.eval (p i) (A.classOf f)) j := by
  rw [Matching.row, h.coeff_eq, map_sum, LinearMap.sum_apply]
  change _ = ∑ i, M.coeff j i * A.orbital (p i) f
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.linearCombination_single, LinearMap.smul_apply, smul_eq_mul]

theorem Enumerates.eval (h : m.Enumerates δ p M j) {L : A.Q →ₗ[ℂ] B.Q}
    (ht : m.IsTransfer L) (x : A.Q) :
    B.eval δ.val (L x) = M.forward (fun i => A.eval (p i) x) j := by
  obtain ⟨f, rfl⟩ := A.kernel.mkQ_surjective x
  exact (ht f δ).trans (h.row f)

end SimultaneousTransfer.Matching

namespace GeometricTransfer.RealCusp.Coordinates
variable {D : Diagram.{u,v,w}} {m : D.Rows} (C : Coordinates.{u,v,w,t} D m)

/-- The same columns enumerate every matching row over a regular elliptic fibre. -/
def Enumerated : Prop := ∀ a j, (m (C.row a j).1).Enumerates (C.row a j).2
  (fun i => C.orbit (C.rep ⟨a, i⟩)) (C.matrix a) j

theorem rows_of_enumerated (h : C.Enumerated) : C.Rows := by
  intro f _ a j
  exact (h a j).row f

theorem recover_of_enumerated (h : C.Enumerated) {T : D.source.Q →ₗ[ℂ] D.Elliptic}
    (ht : D.Transfers m T) (x : D.source.Q) (a : C.Fibre) (i : C.I a) :
    C.recover (T x) ⟨a, i⟩ = C.column x a i := by
  have he : C.values (T x) a = (C.matrix a).forward (C.column x a) :=
    funext fun j => (h a j).eval (ht _) x
  change (C.matrix a).backward (C.values (T x) a) i = _
  rw [he, (C.matrix a).left (C.column x a)]

end GeometricTransfer.RealCusp.Coordinates
end Langlands.Endoscopy
