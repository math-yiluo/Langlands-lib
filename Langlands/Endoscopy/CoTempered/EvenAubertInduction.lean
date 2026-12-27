import Langlands.Endoscopy.CoTempered.EvenComparison
import Langlands.Endoscopy.CoTempered.RationalInductionLabels

/-! # Full Aubert comparison at the even orthogonal flags -/

noncomputable section
set_option maxHeartbeats 2700000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.ClassicalTits.Even.FullSystem
open CoTempered CoTempered.RationalRealization.OppositeChart Aubert.General Aubert.Twisted
  Aubert.Twisted.IndexTwo CoTempered.ComponentEuler _root_.Topology
open EvenOrthogonal (StandardFlag)
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.ClassicalTits.Even.PadicFull

universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ} {d : F.Carrierˣ}
    (s : StandardFlag m d)

/-- The special orthogonal subgroup with its open embedding. -/
abbrev specialComponent (m : ℕ) (d : F.Carrierˣ) : OpenSubgroup (fullPoints m d) :=
  ⟨special m d, isOpen_special F m d⟩

/-- The same matrix groups supply both semidirect decompositions. -/
def flagParabolic : IndexTwo.Parabolic (specialComponent m d) (fullM s) where
  P := fullP s
  U := fullN s
  dec := (outer s).split
  closed := (outer s).closed
  inside := fullN_le_special s
  dec₀ := (inner s).split

local instance flagCompact : LocallyCompactSpace (fullM s) :=
  (isClosed_fullM s).locallyCompactSpace

local instance flagIntersectionCompact : LocallyCompactSpace ((special m d).subgroupOf (fullM s)) :=
  (((special m d).subgroupOf (fullM s)).isClosed_of_isOpen
    ((isOpen_special F m d).preimage continuous_subtype_val)).locallyCompactSpace

local instance flagNonarchimedean {G : Type u} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] (H : Subgroup G) : NonarchimedeanGroup H where
  is_nonarchimedean V hV := by
    rw [IsInducing.subtypeVal.nhds_eq_comap, Filter.mem_comap] at hV
    obtain ⟨W, hW, hWV⟩ := hV
    obtain ⟨L, hL⟩ := NonarchimedeanGroup.is_nonarchimedean W (by simpa using hW)
    exact ⟨OpenSubgroup.comap H.subtype continuous_subtype_val L, fun x hx => hWV (hL hx)⟩

local notation "D" => index m d
local notation "B" => leviGroup (specialComponent m d) (fullM s)

variable {E : RationalRealization F.Carrier (special m d)}
    {C : (index m d).TerminalData E.chart.Roots} (c : E.Matches C.family)
    {Q : IndexTwo.Parabolic (specialComponent m d) (fullM s)}

section Stable
variable (hs : s.wing = none ∨ s.cuts.last = m)
    (P : E.OppositeChart Q (flagParabolic s))

theorem stableReflection (h : s.wing = none ∨ s.cuts.last = m) : (D).ε ∈ fullM s :=
  (exists_reflection_full (F := F) (m := m) (d := d)).choose_spec.2 s h

variable {W : ((index m d).levi (fullM s) (stableReflection s hs)).TerminalData P.pairLevi.chart.Roots}
    (l : P.pairLevi.Matches W.family)

/-- For a common flag the comparison retains the exterior orientation. -/
def stableAubert :
    (SmoothRep.finiteLengthProperty.{u,max (u+1) v} (fullM s)).ι ⋙
        normalizedInductionFunctor (outer s).split (outer s).closed ⋙ c.assembled.{u,v} ≅
      (SmoothRep.finiteLengthProperty.{u,max (u+1) v} (fullM s)).ι ⋙ l.assembled.{u,v} ⋙
        normalizedInductionFunctor Q.dec Q.closed ⋙
        (D).signTwist (orientationSign C.action.a P.exterior) C.isOpen :=
  P.matchedMate.{u,v} (stableReflection s hs) c l

/-- The actual assigned Levi label, including its outside action. -/
def stableAubertLabel (Z : CenterRanks) {κ : Type} [Fintype κ] [LinearOrder κ]
    (e : κ ≃ P.pairLevi.chart.Roots)
    (I : (B).ExtensionSystem.{u,max (u+1) v} κ
      (extensionData (L := B) W (Z.levi C.action.a P.exterior) e))
    (π : (B).Irr.{u,max (u+1) v}) :
    E.AssembledComparison.{u,v} C (Z.correction (D))
      ((normalizedInductionFunctor (outer s).split (outer s).closed).obj ((B).model π))
      (Q.ind ((B).model (I.models.dual π))) :=
  P.matchedLabel.{u,v} c Z (stableReflection s hs) l e I π

end Stable

section Wing
variable (hw : s.wing ≠ none) (hl : s.cuts.last ≠ m) (P : E.OppositeChart (flagParabolic s) Q)

theorem wingLevi (h : s.wing ≠ none) (h' : s.cuts.last ≠ m) : fullM s ≤ special m d :=
  (outer s).split.levi_le.trans (fullP_le_special_full s h h')

/-- At either essential wing the comparison uses the connected Levi and both supports. -/
def wingAubert :
    (SmoothRep.finiteLengthProperty.{u,max (u+1) v} (fullM s)).ι ⋙
        normalizedInductionFunctor (outer s).split (outer s).closed ⋙ c.assembled.{u,v} ≅
      (SmoothRep.finiteLengthProperty.{u,max (u+1) v} (fullM s)).ι ⋙
        (P.insideLevi (wingLevi s hw hl)).aubertFunctor ⋙ normalizedInductionFunctor Q.dec Q.closed :=
  P.assembledInside.{u,v} c (wingLevi s hw hl)

/-- The assigned connected dual coefficient at an essential wing. -/
def wingAubertLabel (Z : CenterRanks) (π : (B).Irr.{u,max (u+1) v}) :
    E.AssembledComparison.{u,v} C (Z.correction (D))
      ((normalizedInductionFunctor (outer s).split (outer s).closed).obj ((B).model π))
      (Q.ind ((B).model (((P.insideLevi (wingLevi s hw hl)).packetModels (L := B)
        (fun x => wingLevi s hw hl x.property)).dual π))) :=
  P.insideLabel.{u,v} c Z (wingLevi s hw hl) π

end Wing
end Langlands.Endoscopy.ClassicalTits.Even.FullSystem
