import Langlands.Representation.Aubert.TerminalReindex

/-! # Transport of concentration through an ordered change of indices -/

noncomputable section
open Finset
namespace Langlands.Aubert.CutComplex.Diagram

universe uI uJ uA uB
variable {ι : Type uI} {κ : Type uJ} [LinearOrder ι] [LinearOrder κ]
    [Fintype ι] [Fintype κ] (A : Diagram.{uI,uA} ι) (B : Diagram.{uJ,uB} κ)

/-- Every cycle outside the indicated degree is a boundary. -/
def HomologyConcentratedAt (m : ℕ) : Prop :=
  ∀ k, k ≠ m → ∀ x, A.degreeDifferential k x = 0 → x ∈ A.incomingImage k

/-- Coordinate insertion into the specified degree, zero on other degrees. -/
def injectTerm (k : ℕ) (s : Finset ι) : A.Obj s →ₗ[ℂ] A.Degree k :=
  if h : s.card = k then
    LinearMap.single ℂ (fun t : {t : Finset ι // t.card = k} => A.Obj t.val) ⟨s,h⟩
  else 0

omit [Fintype ι] in
theorem injectTerm_single {k : ℕ} (s : {s : Finset ι // s.card = k}) (x : A.Obj s.val) :
    A.injectTerm k s.val x = Pi.single s x := by
  rw [injectTerm, dite_eq_left s.property]
  rfl

theorem differential_outgoing {k : ℕ} (s : {s : Finset ι // s.card = k}) (x : A.Obj s.val) :
    A.degreeDifferential k (Pi.single s x) = A.outgoing (A.injectTerm (k+1)) s.val x := by
  rw [degreeDifferential_single]
  apply sum_congr rfl
  intro a _
  erw [← injectTerm_single A (nextIndex s a)]
  rfl

namespace ReindexComparison

variable (e : ι ≃o κ)

omit [Fintype ι] [Fintype κ] in
/-- The bijection on indices in any one degree. -/
def indices (k : ℕ) : {s : Finset ι // s.card = k} ≃ {t : Finset κ // t.card = k} :=
  e.toEquiv.finsetCongr.subtypeEquiv fun _ => by simp

variable {e A B} (E : A.ReindexComparison B e)

/-- The coordinatewise comparison in degree `k`. -/
def degreeEquiv (k : ℕ) : A.Degree k ≃ₗ[ℂ] B.Degree k :=
  (LinearEquiv.piCongrRight fun s : {s : Finset ι // s.card = k} => E.equiv s.val).trans
    (LinearEquiv.piCongrLeft ℂ (fun t : {t : Finset κ // t.card = k} => B.Obj t.val)
      (indices e k))

omit [Fintype ι] [Fintype κ] in
theorem degreeEquiv_apply {k : ℕ} (x : A.Degree k) (s : {s : Finset ι // s.card = k}) :
    E.degreeEquiv k x (indices e k s) = E.equiv s.val (x s) :=
  Equiv.piCongrLeft_apply_apply (fun t : {t : Finset κ // t.card = k} => B.Obj t.val)
    (indices e k) (fun s => E.equiv s.val (x s)) s

omit [Fintype ι] [Fintype κ] in
theorem degreeEquiv_single {k : ℕ} (s : {s : Finset ι // s.card = k}) (x : A.Obj s.val) :
    E.degreeEquiv k (Pi.single s x) = Pi.single (indices e k s) (E.equiv s.val x) := by
  funext t
  obtain ⟨u,rfl⟩ := (indices e k).surjective t
  rw [degreeEquiv_apply]
  by_cases hu : u = s
  · subst u
    erw [Pi.single_eq_same, Pi.single_eq_same]
  · erw [Pi.single_eq_of_ne hu, Pi.single_eq_of_ne ((indices e k).injective.ne hu), map_zero]
    rfl

omit [Fintype ι] [Fintype κ] in
theorem degreeEquiv_injectTerm (k : ℕ) (s : Finset ι) (x : A.Obj s) :
    E.degreeEquiv k (A.injectTerm k s x) = B.injectTerm k _ (E.equiv s x) := by
  by_cases hs : s.card = k
  · let t : {s : Finset ι // s.card = k} := ⟨s,hs⟩
    rw [A.injectTerm_single t, E.degreeEquiv_single]
    exact (B.injectTerm_single (indices e k t) _).symm
  · have ht : (s.map e.toEquiv.toEmbedding).card ≠ k := by simpa using hs
    rw [injectTerm, dite_eq_right hs, injectTerm, dite_eq_right ht,
      LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

theorem degreeEquiv_differential (k : ℕ) (x : A.Degree k) :
    E.degreeEquiv (k+1) (A.degreeDifferential k x) = B.degreeDifferential k (E.degreeEquiv k x) := by
  rw [← univ_sum_single x, map_sum, map_sum, map_sum, map_sum]
  refine sum_congr rfl fun s _ => ?_
  erw [degreeEquiv_single, differential_outgoing, differential_outgoing]
  let f := fun u => (E.degreeEquiv (k+1)).toLinearMap.comp (A.injectTerm (k+1) u)
  refine Eq.trans ?_ (E.outgoing_eq f (B.injectTerm (k+1))
    (fun u y => (E.degreeEquiv_injectTerm _ u y).symm) s.val (x s)).symm
  unfold outgoing
  rw [map_sum]
  exact sum_congr rfl fun _ _ => by rw [map_smul]; rfl

theorem degreeEquiv_mem_incoming (k : ℕ) (x : A.Degree k) :
    E.degreeEquiv k x ∈ B.incomingImage k ↔ x ∈ A.incomingImage k := by
  cases k with
  | zero => simp [incomingImage]
  | succ k =>
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := (E.degreeEquiv k).surjective y
      exact ⟨z, (E.degreeEquiv (k+1)).injective ((E.degreeEquiv_differential k z).trans hy)⟩
    · rintro ⟨y,rfl⟩
      exact ⟨E.degreeEquiv k y, (E.degreeEquiv_differential k y).symm⟩

include E in
theorem homologyConcentratedAt_iff (m : ℕ) : A.HomologyConcentratedAt m ↔ B.HomologyConcentratedAt m := by
  constructor
  · intro h k hk y hy
    obtain ⟨x,rfl⟩ := (E.degreeEquiv k).surjective y
    rw [← degreeEquiv_differential, map_eq_zero_iff _ (E.degreeEquiv _).injective] at hy
    exact (E.degreeEquiv_mem_incoming k x).mpr (h k hk x hy)
  · intro h k hk x hx
    apply (E.degreeEquiv_mem_incoming k x).mp
    apply h k hk
    rw [← degreeEquiv_differential, hx, map_zero]

end ReindexComparison
end Langlands.Aubert.CutComplex.Diagram
