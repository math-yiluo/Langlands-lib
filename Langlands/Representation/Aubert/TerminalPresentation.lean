import Langlands.Representation.Aubert.General.FaceDifferential
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Generators and relations for a terminal quotient of a cut diagram -/

noncomputable section
open Finset
universe uI uV uX uY

namespace Langlands.Aubert.CutComplex.Diagram

variable {ι : Type uI} [LinearOrder ι] [Fintype ι] (D : Diagram.{uI,uV} ι)
  {X : Type uX} [AddCommGroup X] [Module ℂ X]
  {Y : Type uY} [AddCommGroup Y] [Module ℂ Y]
  {k : ℕ}

/-- The incoming image, including the zero boundary in degree zero. -/
def incomingImage : (k : ℕ) → Submodule ℂ (D.Degree k)
  | 0 => ⊥
  | k + 1 => LinearMap.range (D.degreeDifferential k)

/-- A realization of the quotient of degree `k` by the incoming image. -/
structure Presentation (k : ℕ) (X : Type uX) [AddCommGroup X] [Module ℂ X] where
  π : D.Degree k →ₗ[ℂ] X
  surj : Function.Surjective π
  ker : LinearMap.ker π = D.incomingImage k

/-- The signed relation on the outgoing edges from `s` for a family of maps. -/
def outgoing (f : ∀ s, D.Obj s →ₗ[ℂ] Y) (s : Finset ι) (x : D.Obj s) : Y :=
  ∑ a : ↥(univ \ s), sign (insert a.val s) a.val •
    f (insert a.val s) (D.map (subset_insert a.val s) x)

namespace Presentation
variable {D} (P : D.Presentation k X)

/-- Map from an individual summand, extended by zero to the other degrees. -/
def gen (s : Finset ι) : D.Obj s →ₗ[ℂ] X :=
  if h : s.card = k then P.π.comp (LinearMap.single ℂ (fun t : {t : Finset ι // t.card = k} => D.Obj t.val) ⟨s, h⟩) else 0

theorem gen_single (s : {s : Finset ι // s.card = k}) (x : D.Obj s.val) :
    P.gen s.val x = P.π (Pi.single s x) := by
  rw [gen, dite_eq_left s.property]
  rfl

theorem gen_zero {s : Finset ι} (hs : s.card ≠ k) : P.gen s = 0 := dite_eq_right hs

theorem relation (s : Finset ι) (x : D.Obj s) : D.outgoing P.gen s x = 0 := by
  by_cases h : s.card + 1 = k
  · subst k
    have hz := LinearMap.mem_ker.mp (show D.degreeDifferential s.card
        (Pi.single ⟨s,rfl⟩ x) ∈ LinearMap.ker P.π by rw [P.ker]; exact ⟨_,rfl⟩)
    rw [degreeDifferential_single, map_sum] at hz
    refine Eq.trans (sum_congr rfl fun a _ => ?_) hz
    erw [map_smul, ← P.gen_single (nextIndex ⟨s, rfl⟩ a)]
    rfl
  · apply sum_eq_zero
    intro a _
    have hne : (insert a.val s).card ≠ k := by
      rw [card_insert_of_notMem (mem_sdiff.mp a.property).2]
      exact h
    rw [P.gen_zero hne, LinearMap.zero_apply, smul_zero]

/-- Check a linear map on the classes of individual summands. -/
theorem hom_ext {f g : X →ₗ[ℂ] Y} (h : ∀ s x, f (P.gen s x) = g (P.gen s x)) : f = g := by
  ext x
  obtain ⟨y,rfl⟩ := P.surj x
  rw [← univ_sum_single y, map_sum, map_sum, map_sum]
  exact sum_congr rfl fun s _ => by rw [← P.gen_single]; exact h _ _

private def assemble (f : ∀ s, D.Obj s →ₗ[ℂ] Y) (k : ℕ) : D.Degree k →ₗ[ℂ] Y :=
  ∑ s : {s : Finset ι // s.card = k}, (f s.val).comp (LinearMap.proj s)

private theorem assemble_single (f : ∀ s, D.Obj s →ₗ[ℂ] Y)
    (s : {s : Finset ι // s.card = k}) (x : D.Obj s.val) :
    assemble f k (Pi.single s x) = f s.val x := by
  rw [assemble, LinearMap.sum_apply, sum_eq_single s]
  · simp
  · intro t _ hne
    simp [Pi.single_eq_of_ne hne]
  · simp

private theorem assemble_boundary (f : ∀ s, D.Obj s →ₗ[ℂ] Y)
    (hf : ∀ s x, D.outgoing f s x = 0) (k : ℕ) :
    D.incomingImage k ≤ LinearMap.ker (assemble f k) := by
  cases k with
  | zero => exact bot_le
  | succ k =>
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, ← univ_sum_single y, map_sum, map_sum]
    apply sum_eq_zero
    intro s _
    rw [degreeDifferential_single, map_sum]
    refine Eq.trans (sum_congr rfl fun a _ => ?_) (hf s.val (y s))
    erw [map_smul, assemble_single f (nextIndex s a)]
    rfl

/-- A family supported in degree `k` descends whenever it satisfies the outgoing
relations. This also covers `k = 0`. -/
theorem exists_desc (f : ∀ s, D.Obj s →ₗ[ℂ] Y)
    (h0 : ∀ s, s.card ≠ k → f s = 0) (hf : ∀ s x, D.outgoing f s x = 0) :
    ∃ g : X →ₗ[ℂ] Y, ∀ s x, g (P.gen s x) = f s x := by
  have hker := P.ker.le.trans (assemble_boundary f hf k)
  refine ⟨P.π.liftOfSurjective P.surj ⟨assemble f k, hker⟩, fun s x => ?_⟩
  by_cases hs : s.card = k
  · rw [P.gen_single ⟨s,hs⟩ x, LinearMap.equivOfSurjective_apply P.surj hker, assemble_single]
  · rw [P.gen_zero hs, h0 s hs, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

end Presentation
end Langlands.Aubert.CutComplex.Diagram
