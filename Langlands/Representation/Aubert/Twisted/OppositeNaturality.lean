import Langlands.Representation.Aubert.Twisted.NormalizedMaps
import Langlands.Representation.Aubert.Twisted.OppositeInduction

/-! # Naturality of opposite induction on exchanged pairs -/

noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Aubert.Twisted.IndexTwo
open CategoryTheory

universe i g r
variable {G : Type g} [Group G] [TopologicalSpace G] {ι κ : Type i}
    [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]

namespace TerminalData
variable {H : Subgroup G} [LocallyCompactSpace H] [NonarchimedeanGroup H]
    {D : IndexTwo H} (C : D.TerminalData ι) (k : ℕ)
    {A A' : SmoothRep.{0,g,max g r} ℂ G} {B B' : SmoothRep.{0,g,max g r} ℂ H}
    (S : D.SupportModel A.representation B.representation)
    (S' : D.SupportModel A'.representation B'.representation)

/-- The image under signed duality of a map of pairs still respects the first inclusion. -/
theorem mapModel_inc (f : A ⟶ A') (a : B ⟶ B')
    (hf : ∀ x : B, SmoothRep.hom f (S.inc x) = S'.inc (SmoothRep.hom a x))
    (x : (C.connected.{i,g,r} k).obj B) :
    SmoothRep.hom ((C.fullFunctor.{i,g,r} k).map f) ((C.mapModel k (A := A) (B := B) S).inc x) =
      (C.mapModel k (A := A') (B := B') S').inc (SmoothRep.hom ((C.connected.{i,g,r} k).map a) x) := by
  have h := SupportModel.map_inclusion (A := A) (A' := A') (B := B) (B' := B') S S'
    (C.connected.{i,g,r} k) (C.fullFunctor.{i,g,r} k) (C.restriction.{i,g,r} k) f a hf
  exact congrArg (fun u : (C.connected.{i,g,r} k).obj B ⟶
    SmoothRep.restrictSubgroup H ((C.fullFunctor.{i,g,r} k).obj A') => SmoothRep.hom u x) h

/-- A connected square on first summands lifts to a square in the full category. -/
theorem compareIso_natural {X X' : SmoothRep.{0,g,max i g r} ℂ G}
    {Y Y' : SmoothRep.{0,g,max i g r} ℂ H}
    (U : D.SupportModel X.representation Y.representation)
    (U' : D.SupportModel X'.representation Y'.representation)
    (e : (C.connected.{i,g,r} k).obj B ≅ Y) (e' : (C.connected.{i,g,r} k).obj B' ≅ Y')
    (f : A ⟶ A') (a : B ⟶ B') (v : X ⟶ X') (b : Y ⟶ Y')
    (hf : ∀ x : B, SmoothRep.hom f (S.inc x) = S'.inc (SmoothRep.hom a x))
    (hv : ∀ y : Y, SmoothRep.hom v (U.inc y) = U'.inc (SmoothRep.hom b y))
    (h : (C.connected.{i,g,r} k).map a ≫ e'.hom = e.hom ≫ b) :
    (C.fullFunctor.{i,g,r} k).map f ≫
        (C.compareIso k (A := A') (B := B') (X := X') (Y := Y') S' U' e').hom =
      (C.compareIso k (A := A) (B := B) (X := X) (Y := Y) S U e).hom ≫ v := by
  apply ObjectProperty.hom_ext
  apply Rep.hom_ext
  refine (C.compare_natural.{i,g,r} k (A := A) (A' := A') (B := B) (B' := B') S S' U U'
    (SmoothRep.equivOfIso e) (SmoothRep.equivOfIso e') f a (SmoothRep.hom v) hf ?_).symm
  intro x
  have hx := congrArg (fun u : (C.connected.{i,g,r} k).obj B ⟶ Y' => SmoothRep.hom u x) h
  exact (hv (SmoothRep.hom e.hom x)).trans (congrArg U'.inc hx.symm)

end TerminalData

namespace Parabolic
variable [LocallyCompactSpace G] [NonarchimedeanGroup G] {K : OpenSubgroup G}
    [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup]
    {M : Subgroup G} {D : IndexTwo K.toSubgroup}
    (R Q : Parabolic K M) (C : D.TerminalData ι) (k : ℕ)
    {A A' : SmoothRep.{0,g,max g r} ℂ M}

/-- For a connected Levi all induced maps in a connected comparison square lift. -/
theorem oppositeInside_natural (hM : M ≤ K.toSubgroup)
    {X X' : SmoothRep.{0,g,max i g r} ℂ M}
    (e : (C.connected.{i,g,r} k).obj (R.indFirst hM A) ≅ Q.indFirst hM X)
    (e' : (C.connected.{i,g,r} k).obj (R.indFirst hM A') ≅ Q.indFirst hM X')
    (f : A ⟶ A') (v : X ⟶ X')
    (h : (C.connected.{i,g,r} k).map (R.indFirstMap hM f) ≫ e'.hom = e.hom ≫ Q.indFirstMap hM v) :
    (C.fullFunctor.{i,g,r} k).map (R.indMap f) ≫ (R.oppositeInside Q C k hM A' X' e').hom =
      (R.oppositeInside Q C k hM A X e).hom ≫ Q.indMap v :=
  C.compareIso_natural.{i,g,r} k (A := R.ind A) (A' := R.ind A')
    (B := R.indFirst hM A) (B' := R.indFirst hM A') (X := Q.ind X) (X' := Q.ind X')
    (Y := Q.indFirst hM X) (Y' := Q.indFirst hM X')
    (R.inducedInside D hM A) (R.inducedInside D hM A')
    (Q.inducedInside D hM X) (Q.inducedInside D hM X') e e'
    (R.indMap f) (R.indFirstMap hM f) (Q.indMap v) (Q.indFirstMap hM v)
    (R.inducedInside_inc D hM f) (Q.inducedInside_inc D hM v) h

variable [LocallyCompactSpace (K.toSubgroup.subgroupOf M)]
    [NonarchimedeanGroup (K.toSubgroup.subgroupOf M)]
    (hε : D.ε ∈ M) (L : (D.levi M hε).TerminalData κ) (l : ℕ)
    {B B' : SmoothRep.{0,g,max g r} ℂ (K.toSubgroup.subgroupOf M)}

/-- An induced map of Levi pairs goes to the induction of its signed Levi dual,
provided the connected comparison is natural on the first constituents. -/
theorem oppositePair_natural
    (S : (D.levi M hε).SupportModel A.representation B.representation)
    (S' : (D.levi M hε).SupportModel A'.representation B'.representation)
    (e : (C.connected.{i,g,r} k).obj (R.ind₀ B) ≅ Q.ind₀ ((L.connected.{i,g,r} l).obj B))
    (e' : (C.connected.{i,g,r} k).obj (R.ind₀ B') ≅ Q.ind₀ ((L.connected.{i,g,r} l).obj B'))
    (f : A ⟶ A') (a : B ⟶ B')
    (hf : ∀ x : B, SmoothRep.hom f (S.inc x) = S'.inc (SmoothRep.hom a x))
    (h : (C.connected.{i,g,r} k).map (R.ind₀Map a) ≫ e'.hom =
        e.hom ≫ Q.ind₀Map ((L.connected.{i,g,r} l).map a)) :
    (C.fullFunctor.{i,g,r} k).map (R.indMap f) ≫
        (R.oppositePair Q C k hε L l (A := A') (B := B') S' e').hom =
      (R.oppositePair Q C k hε L l (A := A) (B := B) S e).hom ≫
        Q.indMap ((L.fullFunctor.{i,g,r} l).map f) := by
  let T := L.mapModel.{i,g,r} l (A := A) (B := B) S
  let T' := L.mapModel.{i,g,r} l (A := A') (B := B') S'
  let U := Q.inducedPair D hε (A := (L.fullFunctor.{i,g,r} l).obj A)
    (B := (L.connected.{i,g,r} l).obj B) T
  let U' := Q.inducedPair D hε (A := (L.fullFunctor.{i,g,r} l).obj A')
    (B := (L.connected.{i,g,r} l).obj B') T'
  exact C.compareIso_natural.{i,g,r} k (A := R.ind A) (A' := R.ind A') (B := R.ind₀ B) (B' := R.ind₀ B')
    (X := Q.ind ((L.fullFunctor.{i,g,r} l).obj A)) (X' := Q.ind ((L.fullFunctor.{i,g,r} l).obj A'))
    (Y := Q.ind₀ ((L.connected.{i,g,r} l).obj B)) (Y' := Q.ind₀ ((L.connected.{i,g,r} l).obj B'))
    (R.inducedPair D hε (A := A) (B := B) S) (R.inducedPair D hε (A := A') (B := B') S')
    U U' e e' (R.indMap f) (R.ind₀Map a) (Q.indMap ((L.fullFunctor.{i,g,r} l).map f))
    (Q.ind₀Map ((L.connected.{i,g,r} l).map a)) (R.inducedPair_inc D hε S S' f a hf)
    (Q.inducedPair_inc D hε T T' ((L.fullFunctor.{i,g,r} l).map f) ((L.connected.{i,g,r} l).map a)
      (L.mapModel_inc l S S' f a hf)) h

universe u v

/-- A natural connected comparison on a family of first constituents gives
a natural full comparison on the corresponding family of Levi pairs. -/
def oppositePairIso {Z : Type u} [Category.{v} Z]
    (V : Z ⥤ SmoothRep.{0,g,max g r} ℂ M)
    (W : Z ⥤ SmoothRep.{0,g,max g r} ℂ (K.toSubgroup.subgroupOf M))
    (S : ∀ z, (D.levi M hε).SupportModel (V.obj z).representation (W.obj z).representation)
    (hs : ∀ {z z'} (f : z ⟶ z') (x : W.obj z),
      SmoothRep.hom (V.map f) ((S z).inc x) = (S z').inc (SmoothRep.hom (W.map f) x))
    (e : W ⋙ R.ind₀Functor ⋙ C.connected.{i,g,r} k ≅
      W ⋙ L.connected.{i,g,r} l ⋙ Q.ind₀Functor) :
    V ⋙ Langlands.Aubert.General.normalizedInductionFunctor R.dec R.closed ⋙
        C.fullFunctor.{i,g,r} k ≅
      V ⋙ L.fullFunctor.{i,g,r} l ⋙ Langlands.Aubert.General.normalizedInductionFunctor Q.dec Q.closed :=
  NatIso.ofComponents (fun z => R.oppositePair Q C k hε L l
    (A := V.obj z) (B := W.obj z) (S z) (e.app z))
    (fun {z z'} f => R.oppositePair_natural Q C k hε L l
      (A := V.obj z) (B := W.obj z) (A' := V.obj z') (B' := W.obj z')
      (S z) (S z') (e.app z) (e.app z') (V.map f) (W.map f) (hs f) (e.hom.naturality f))

end Parabolic
end Langlands.Aubert.Twisted.IndexTwo
