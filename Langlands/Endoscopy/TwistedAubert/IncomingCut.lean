import Langlands.Endoscopy.TwistedAubert.UniformTopCut
import Langlands.Representation.Aubert.EquivariantTerminalPresentation

/-! # The map from a cut term to the terminal quotient -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex
open GeneralLinear Aubert Aubert.ActualCutComplex
universe u v uI uV uX

open Finset in
private theorem gen_map_erase {ι : Type uI} [LinearOrder ι] [Fintype ι]
    {C : CutComplex.Diagram.{uI,uV} ι} {X : Type uX} [AddCommGroup X] [Module ℂ X]
    {k : ℕ} (P : C.Presentation k X) (s : Finset ι) (hs : s.card = k)
    (hzero : ∀ t : Finset ι, t.card = k → t ≠ s → Subsingleton (C.Obj t))
    (i : ι) (hi : i ∈ s) (y : C.Obj (s.erase i)) :
    P.gen s (C.map (erase_subset i s) y) = 0 := by
  let a : ↥(univ \ s.erase i) := ⟨i, by simp⟩
  have h := P.relation (s.erase i) y
  rw [CutComplex.Diagram.outgoing, sum_eq_single a] at h
  · have hsign : CutComplex.sign (insert a.val (s.erase i)) a.val ≠ 0 :=
      pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    have hz := (smul_eq_zero.mp h).resolve_left hsign
    have heq (t : Finset ι) (ht : s.erase i ⊆ t) (he : t = s) :
        P.gen t (C.map ht y) = P.gen s (C.map (erase_subset i s) y) := by
      subst t
      rfl
    exact (heq _ (subset_insert i (s.erase i)) (insert_erase hi)).symm.trans hz
  · intro b _ hba
    have hcard : (insert b.val (s.erase i)).card = k := by
      rw [card_insert_of_notMem (mem_sdiff.mp b.property).2, card_erase_add_one hi, hs]
    have hne : insert b.val (s.erase i) ≠ s := by
      intro he
      have hm : i ∈ insert b.val (s.erase i) := by rw [he]; exact hi
      exact hba (Subtype.ext ((mem_insert.mp hm).resolve_right (notMem_erase i s)).symm)
    let := hzero _ hcard hne
    rw [Subsingleton.elim (C.map (subset_insert b.val (s.erase i)) y) 0, map_zero, smul_zero]
  · simp

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p}
  {D : E.TopologicalData} {n : ℕ} (Z : GLComplex.{u,v} D n)

/-- The class of a vector supported at the cuts of `B`, in the quotient of
that degree by its incoming differential. -/
def termProjection (B : BlockShape n) : letI := D.topology
    (Z.termRep B.cuts).IntertwiningMap (Z.last (B.length - 1)).val.representation :=
  letI := D.topology
  (Z.projection (B.length - 1)).comp (Z.insertTerm B)

/-- With uniform cuspidal support every class comes from this single term. -/
theorem termProjection_surjective_of_uniform {B : BlockShape n} (hn : 0 < n)
    (hB : ∀ i j, B.size i = B.size j) (hs : Z.Supported B) : letI := D.topology
    Function.Surjective (Z.termProjection B) := by
  let := D.topology
  intro y
  obtain ⟨x, rfl⟩ := (Z.resolves B hs).2.2 y
  obtain ⟨f, rfl⟩ := Z.insertTerm_surjective_of_uniform hn hB hs x
  exact ⟨f, rfl⟩

private theorem projection_eq_π (k : ℕ) : letI := D.topology
    ∀ x, Z.projection k x =
      (ActualCutComplex.terminalPresentation.{v,u} E D Z.A Z.finite k).π x := by
  let := D.topology
  cases k <;> intro x <;> rfl

theorem termProjection_eq_gen (B : BlockShape n) : letI := D.topology
    ∀ f, Z.termProjection B f =
      (ActualCutComplex.terminalPresentation.{v,u} E D Z.A Z.finite (B.length - 1)).gen
        B.cuts f := by
  let := D.topology
  intro f
  let P := ActualCutComplex.terminalPresentation.{v,u} E D Z.A Z.finite (B.length - 1)
  change Z.projection (B.length - 1) (Z.insertTerm B f) = P.gen B.cuts f
  rw [projection_eq_π, P.gen_single ⟨B.cuts, B.cuts_card⟩]
  rfl

/-- If all the other terms of this degree vanish, each incoming map to the
term for `B` is killed separately by the terminal projection. -/
theorem projection_insertTerm_map_erase (B : BlockShape n) : letI := D.topology
    let C := diagram D (action D Z.A)
    (∀ s : Finset (Fin (n - 1)), s.card = B.length - 1 → s ≠ B.cuts → Subsingleton (C.Obj s)) →
    ∀ i ∈ B.cuts, ∀ y : C.Obj (B.cuts.erase i),
      Z.projection (B.length - 1)
        (Z.insertTerm B (C.map (Finset.erase_subset i B.cuts) y)) = 0 := by
  let := D.topology
  intro C hzero i hi y
  let P := ActualCutComplex.terminalPresentation.{v,u} E D Z.A Z.finite (B.length - 1)
  change Z.termProjection B (C.map (Finset.erase_subset i B.cuts) y) = 0
  rw [termProjection_eq_gen]
  exact gen_map_erase P.toPresentation B.cuts B.cuts_card hzero i hi y

end Langlands.Endoscopy.TwistedAubert.GLComplex
