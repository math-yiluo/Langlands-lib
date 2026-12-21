import Langlands.Endoscopy.Classification.LocalAubertOperators
import Langlands.Endoscopy.Classification.LeviExpansion
import Langlands.Representation.Aubert.General.GroupTransport

/-! # Standard cuts for the connected packet operator -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet Aubert.General.RationalPointFamily
open scoped Classical CategoryTheory.MonObj
universe u v w i g r o

/-- The ordinary parabolics, their Levis and radicals, and the dimensions
of the split centers, all in the coordinates of a rational chart. -/
def LocalGroup.RationalChart.StandardCuts
    {k : Type g} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (D : LocalGroup.RationalChart k)
    {L : LocalGroup.{g}} (e : D.X ≃ₜ* L.X)
    {H : OpenSubgroup L.X} {P : Type} (C : LocalGroup.Cuts.{g,r} L H P) : Prop :=
  ∃ t : P ≃ Finset D.Roots, ∀ p,
    C.rank p = GroupScheme.rationalCharacterRank
      (GroupScheme.Standard.leviScheme D.i D.ν (rootSet D.i D.ν (t p))) ∧
    (∀ y : H.toSubgroup, y ∈ (C.cut p).P ↔ e.symm y.val ∈ parabolic D.i D.ν (t p)) ∧
    (∀ y : H.toSubgroup, y ∈ (C.cut p).M ↔ e.symm y.val ∈ levi D.i D.ν (t p)) ∧
    (∀ y : H.toSubgroup, y ∈ (C.cut p).U ↔ e.symm y.val ∈ unipotent D.i D.ν (t p))

/-- Transport the rational character expansion to the given full test
measure and specialize to connected groups of the packet table. -/
def OrderedConnectedStatement : Prop :=
  ∀ {k : Type g} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k],
    (∀ (D : LocalGroup.RationalChart k) {L : LocalGroup.{g}} (e : D.X ≃ₜ* L.X)
      (hc : ∀ y, y ∈ L.identity) {H : OpenSubgroup L.X} (_hH : ∀ y, y ∈ H)
      {P : Type} [Fintype P] (C : LocalGroup.Cuts.{g,max (g+1) r} L H P),
      D.StandardCuts e C → ∀ π, (D.atGroup.{g,r,g} e hc).inner π = C.alternating π) ∧
    (∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
      {B : PacketTable.{u,v,w,i,g,max (g+1) r,o} K}
      (T : B.Operators k) (x : Key K) (s : A (B.P x).I)
      (h : B.C.kind (B.P x).group ≠ .evenO) {P : Type} [Fintype P]
      (C : LocalGroup.Cuts.{g,max (g+1) r} (B.group x) (B.acting x s) P),
      (T.chart (B.P x).group h).StandardCuts (T.equiv _ h) C →
        T.models.Induction x s C)

end Langlands.Endoscopy.Classification
