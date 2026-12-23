import Langlands.Endoscopy.TwistedAubert.SingleFlag
import Langlands.Endoscopy.TwistedAubert.JacquetExchange
import Langlands.Representation.Aubert.WholeShape

/-! # The Weyl flag at the empty cut -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex
open GeneralLinear Geometric Aubert Aubert.ActualCutComplex
universe u v
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData}
    {n : ℕ} (X : GLComplex.{u,v} D n) {s : Cuts n}

set_option maxHeartbeats 1200000 in
/-- Evaluation at one followed by removal of the trivial Jacquet quotient. -/
def wholeEquiv (h : (shape s).length = 1) :
    (X.termRep s).Equiv (action D X.A) :=
  letI := D.topology
  inductionJacquetSingleBlockEquiv E D (shape s) h X.A

set_option maxHeartbeats 1200000 in
theorem whole_intertwines (hs : reflect s = s) (h : (shape s).length = 1)
    (x : Term D (action D X.A) s) :
    X.wholeEquiv h (X.termOp s x) = X.T (X.wholeEquiv h x) := by
  let := D.topology
  let := D.generalLinearTopologicalGroup n
  rw [X.termOp_stable hs]
  let e := singleBlockJacquetEquiv E D (shape s) h (action D X.A)
  change e (X.stableValue hs (x.1.1 (X.θ.symm 1))) = X.T (e (x.1.1 1))
  rw [map_one]
  obtain ⟨v,hv⟩ := (shape s).jacquetMk_surjective (action D X.A) (x.1.1 1)
  rw [← hv,X.stableValue_mk]
  rfl

theorem empty_length (hn : 0 < n) : (shape (∅ : Cuts n)).length = 1 := by
  let B := shape (∅ : Cuts n)
  have he : B.cuts = ∅ := BlockShape.cuts_cutEquiv_symm _
  have hc := B.cuts_card
  rw [he, Finset.card_empty] at hc
  have hp := B.toComposition.length_pos_iff.mpr hn
  simp only [BlockShape.toComposition, Composition.length, List.length_ofFn] at hp
  change B.length = 1
  omega

set_option maxHeartbeats 800000 in
def emptyFlag (hn : 0 < n) (B : BlockShape n) (u₀ : Equiv.Perm (Fin n)) :
    WeylFlag (Rep.of (X.termRep ∅)) (X.termOp ∅) (Rep.of (action D X.A)) X.T.toLinearMap B
      (shape ∅) u₀ :=
  WeylFlag.single (R := Rep.of (X.termRep ∅)) (S := Rep.of (action D X.A)) (T := X.termOp ∅)
    (empty_length hn) (X.wholeEquiv (empty_length hn)) X.T
      (X.whole_intertwines (by simp [reflect]) (empty_length hn)) B u₀

namespace Columns
variable {Y : GLComplex.{u,v} D n} (L : Y.Columns) {r : ℕ} {P : PairSizes n r}
    {σ : Equiv.Perm (Fin L.shape.length)} (pairs : ColumnOrbits L.shape σ P)

/-- The comparison of evaluations is needed only at proper stable parabolics. -/
def ProperEvaluations : Prop :=
  ∀ (s : Cuts n), s.Nonempty → ∀ (hs : reflect s = s), ∃ O : SupportOrder D L.shape
    (Aubert.ActualCutComplex.shape s), Nonempty (L.Evaluations O pairs hs)

set_option maxHeartbeats 900000 in
def weylData_of_proper (hn : 0 < n) (h : L.ProperEvaluations pairs) : L.WeylData r where
  sizes := P
  σ := σ
  pairs := pairs
  u₀ := pairs.coordinates
  blocks := pairs.coordinates_block
  flags := by
    intro s hs
    rcases s.eq_empty_or_nonempty with rfl|hne
    · exact ⟨Y.emptyFlag hn L.shape pairs.coordinates⟩
    obtain ⟨O,⟨R⟩⟩ := h s hne hs
    refine weylFlag_of_domains R.domains O.index pairs.coordinates ?_ (L.support_vanish O hn) R.fixed
    intro i
    rw [R.partner]
    exact pairs.partner_coset O.index hs i

end Columns
end Langlands.Endoscopy.TwistedAubert.GLComplex
