import Langlands.Representation.CuspidalInduction.CoverOrbit

/-! One orbit assignment, indexed by the representations themselves.
Only the section at the least depth is asserted to be unique. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands
universe k u v w t
variable {κ : Type k} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {E : Type v} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] {T : Type t} [TopologicalSpace T] [MulAction G T]
    (D : DepthGeometry G T) {q : E →* G} {χ : q.ker →* κˣ}

def NaturalChoice (χ : q.ker →* κˣ) (C : SmoothRep.{k,v,w} κ E → Prop) : Prop :=
  ∃ O : ∀ A : SmoothRep.{k,v,w} κ E, C A → Set (T × Submodule κ A),
    (∀ A c, (∃! i : Splittings D q, Occurring D A.representation i) ∧
      ∀ i : Splittings D q, Occurring D A.representation i → RealizesAt D χ A.representation i (O A c)) ∧
    ∀ A B c d (e : A.representation.Equiv B.representation), transport e (O A c) = O B d

variable [T2Space E] (ext : Extension q) (C : SmoothRep.{k,v,w} κ E → Prop)
    (hi : ∀ A, C A → A.IsIrreducible) (gen : ∀ A, C A → Genuine χ A.representation)
    (adm : ∀ A, C A → IsAdmissible A.representation)
    (start : ∀ A, C A → ∃! i : Splittings D q, Occurring D A.representation i)

include ext hi gen adm start in
theorem choice_of_projectors
    (P : ∀ i : Splittings D q, ∀ A, C A → Occurring D A.representation i → T → Module.End κ A)
    (sep : letI := MulAction.compHom T q
           ∀ i A h a, SeparatedFamily A.representation (P i A h a))
    (nz : ∀ i A h a, ∃ x, P i A h a x ≠ 0)
    (fixed : ∀ i A h a x, LinearMap.range (P i A h a x) ≤
      fixedVectors A.representation (i.2.lift x).range)
    (natural : ∀ i A B h k a b (e : Representation.Equiv A.representation B.representation) x v,
      e.toLinearEquiv (P i A h a x v) = P i B k b x (e.toLinearEquiv v)) :
    NaturalChoice D χ C := by
  let O := fun A h => locus (P (start A h).exists.choose A h (start A h).exists.choose_spec)
  have at_start (A) (h : C A) (i : Splittings D q) (a : Occurring D A.representation i) :
      O A h = locus (P i A h a) := by
    have eq := (start A h).unique a (start A h).exists.choose_spec
    subst i
    rfl
  refine ⟨O,fun A h => ⟨start A h,fun i a => ?_⟩,?_⟩
  · rw [at_start A h i a]
    exact realizes_at D ext (gen A h) (hi A h) (adm A h) i
      (sep i A h a) (nz i A h a) (fixed i A h a)
  intro A B h k e
  obtain ⟨i,a,_⟩ := start A h
  have b := transport_occurring D a e
  rw [at_start A h i a,at_start B k i b]
  exact transport_locus e (natural i A B h k a b e)

end CuspidalInduction.Cover
