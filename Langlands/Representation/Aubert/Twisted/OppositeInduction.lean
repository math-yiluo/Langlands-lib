import Langlands.Representation.Aubert.Twisted.NormalizedSupports
import Langlands.Representation.Aubert.Twisted.TerminalInduction
import Langlands.Representation.Aubert.Twisted.RestrictionPair
import Langlands.Representation.Smooth.Admissibility.Extension

/-! # Extending the opposite induction comparison from one connected summand -/

noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Aubert.Twisted.IndexTwo
open CategoryTheory Langlands.Aubert.General

universe i g r
variable {G : Type g} [Group G] [TopologicalSpace G] {ι κ : Type i}
    [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]

section First
variable {H : Subgroup G} {D : IndexTwo H} {A : SmoothRep.{0,g,r} ℂ G}

/-- A subrepresentation of the restriction as a smooth representation. -/
abbrev firstObject (S : Subrepresentation (A.representation.comp H.subtype)) :
    SmoothRep.{0,g,r} ℂ H :=
  SmoothRep.of S.toRepresentation (isSmooth_subrepresentation
    (SmoothRep.restrictSubgroup H A).isSmooth S)

variable [LocallyCompactSpace H] [NonarchimedeanGroup H]
    (C : D.TerminalData ι) (k : ℕ)

/-- The full isomorphism determined by the connected isomorphism on one support. -/
def TerminalData.compareIso {A : SmoothRep.{0,g,max g r} ℂ G}
    {B : SmoothRep.{0,g,max g r} ℂ H}
    {X : SmoothRep.{0,g,max i g r} ℂ G} {Y : SmoothRep.{0,g,max i g r} ℂ H}
    (S : D.SupportModel A.representation B.representation)
    (U : D.SupportModel X.representation Y.representation)
    (a : (C.connected.{i,g,r} k).obj B ≅ Y) : (C.fullFunctor.{i,g,r} k).obj A ≅ X :=
  SmoothRep.mkIso (C.compare.{i,g,r} k (A := A) (B := B) S U (SmoothRep.equivOfIso a))

/-- For irreducibles with reducible restrictions the assigned full extension is
identified by a comparison on a single pair of proper constituents. -/
def TerminalData.assignedPair {A : SmoothRep.{0,g,max g r} ℂ G}
    {X : SmoothRep.{0,g,max i g r} ℂ G}
    (hA : A.IsIrreducible) (hX : X.IsIrreducible)
    (S : Subrepresentation (A.representation.comp H.subtype)) (hn : S ≠ ⊥) (hp : S ≠ ⊤)
    (U : Subrepresentation (X.representation.comp H.subtype)) (un : U ≠ ⊥) (up : U ≠ ⊤)
    (a : (C.connected.{i,g,r} k).obj (firstObject (A := A) S) ≅ firstObject (A := X) U) :
    (C.fullFunctor.{i,g,r} k).obj A ≅ X :=
  C.compareIso.{i,g,r} k (A := A) (B := firstObject (A := A) S)
    (X := X) (Y := firstObject (A := X) U)
    (D.restrictionPair hA S hn hp) (D.restrictionPair hX U un up) a

end First

namespace Parabolic
variable [LocallyCompactSpace G] [NonarchimedeanGroup G] {K : OpenSubgroup G}
    [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup]
    {M : Subgroup G} {D : IndexTwo K.toSubgroup}
    (R Q : Parabolic K M) (C : D.TerminalData ι) (k : ℕ)

/-- For a connected Levi the induction comparison extends from the functions
supported on the identity component. The target coefficient may be any chosen
model of the connected dual. -/
def oppositeInside (hM : M ≤ K.toSubgroup) (A : SmoothRep.{0,g,max g r} ℂ M)
    (X : SmoothRep.{0,g,max i g r} ℂ M)
    (a : (C.connected.{i,g,r} k).obj (R.indFirst hM A) ≅ Q.indFirst hM X) :
    (C.fullFunctor.{i,g,r} k).obj (R.ind A) ≅ Q.ind X :=
  C.compareIso.{i,g,r} k (A := R.ind A) (B := R.indFirst hM A)
    (X := Q.ind X) (Y := Q.indFirst hM X)
    (R.inducedInside D hM A) (Q.inducedInside D hM X) a

variable [LocallyCompactSpace (K.toSubgroup.subgroupOf M)]
    [NonarchimedeanGroup (K.toSubgroup.subgroupOf M)]
    (hε : D.ε ∈ M) (L : (D.levi M hε).TerminalData κ) (l : ℕ)

/-- For an exchanged Levi pair, the opposite coefficient is the signed terminal
quotient on the full Levi. Its first summand is the ordinary Levi terminal quotient. -/
def oppositePair {A : SmoothRep.{0,g,max g r} ℂ M}
    {B : SmoothRep.{0,g,max g r} ℂ (K.toSubgroup.subgroupOf M)}
    (S : (D.levi M hε).SupportModel A.representation B.representation)
    (a : (C.connected.{i,g,r} k).obj (R.ind₀ B) ≅ Q.ind₀ ((L.connected.{i,g,r} l).obj B)) :
    (C.fullFunctor.{i,g,r} k).obj (R.ind A) ≅ Q.ind ((L.fullFunctor.{i,g,r} l).obj A) :=
  C.compareIso.{i,g,r} k (A := R.ind A) (B := R.ind₀ B)
    (X := Q.ind ((L.fullFunctor.{i,g,r} l).obj A)) (Y := Q.ind₀ ((L.connected.{i,g,r} l).obj B))
    (R.inducedPair D hε (A := A) (B := B) S)
    (Q.inducedPair D hε (A := (L.fullFunctor.{i,g,r} l).obj A) (B := (L.connected.{i,g,r} l).obj B)
      (L.mapModel.{i,g,r} l (A := A) (B := B) S)) a

variable {A : SmoothRep.{0,g,max g r} ℂ M} (hA : A.IsIrreducible)
    (S : Subrepresentation (A.representation.comp (K.toSubgroup.subgroupOf M).subtype))
    (hn : S ≠ ⊥) (hp : S ≠ ⊤)

/-- The reducible restriction case for any choice of nonzero proper constituent. -/
def oppositeRestriction
    (a : (C.connected.{i,g,r} k).obj (R.ind₀ (firstObject (A := A) S)) ≅
      Q.ind₀ ((L.connected.{i,g,r} l).obj (firstObject (A := A) S))) :
    (C.fullFunctor.{i,g,r} k).obj (R.ind A) ≅ Q.ind ((L.fullFunctor.{i,g,r} l).obj A) :=
  R.oppositePair.{i,g,r} Q C k hε L l (A := A) (B := firstObject (A := A) S)
    ((D.levi M hε).restrictionPair hA S hn hp) a

/-- Use an assigned full Levi representation, identified by the connected assigned
constituent. The final map is induced by the full Levi comparison. -/
def oppositeAssigned {X : SmoothRep.{0,g,max i g r} ℂ M} (hX : X.IsIrreducible)
    (U : Subrepresentation (X.representation.comp (K.toSubgroup.subgroupOf M).subtype))
    (un : U ≠ ⊥) (up : U ≠ ⊤)
    (a : (C.connected.{i,g,r} k).obj (R.ind₀ (firstObject (A := A) S)) ≅
      Q.ind₀ ((L.connected.{i,g,r} l).obj (firstObject (A := A) S)))
    (b : (L.connected.{i,g,r} l).obj (firstObject (A := A) S) ≅ firstObject (A := X) U) :
    (C.fullFunctor.{i,g,r} k).obj (R.ind A) ≅ Q.ind X :=
  R.oppositeRestriction.{i,g,r} Q C k hε L l (A := A) hA S hn hp a ≪≫
    (normalizedInductionFunctor Q.dec Q.closed).mapIso
      (L.assignedPair.{i,g,r} l (A := A) (X := X) hA hX S hn hp U un up b)

end Parabolic
end Langlands.Aubert.Twisted.IndexTwo
