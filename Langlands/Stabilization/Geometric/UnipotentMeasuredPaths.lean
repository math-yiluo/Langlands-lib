import Langlands.Stabilization.Geometric.UnipotentHaarComparison
import Langlands.Stabilization.Geometric.UnipotentJointDescent

/-! # Assembling the parabolic comparisons on a represented component -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.RegularOrbit

open GeometricTests LeviMeasuredPlaces TransferRow
attribute [local instance] Component.pointTopology partTopology

variable {F : Type} [Field F] [NumberField F] {A B C D E H : PlaceTests F}
    {a : A.Source} {b : B.Target} {c : C.Source} {d : D.Target}
    {e : E.Source} {h : H.Target}
    {M : PlaceMatching a b} {N : PlaceMatching c d} {Q : PlaceMatching e h}
    {G : GlobalKGroup F} {W : GlobalCentralTorus G} {ζ : W.Character}
    {V : Finset (Place F)} {δ : ζ.RegularStableClass V}
    {K : ArchCompact W V} {frame : V → HaarFrame.{0}} {hζ : ζ.IsUnitary}
    {P : HaarFamily W V} {T : GeometricTests ζ V} {Z : DistributionBasis ζ V T}
    {S : Z.RegularNormalization} {x y : G.Points V}

/-- Row and test common to both descents. -/
structure Ambient (M : PlaceMatching a b) (V : Finset (Place F)) where
  place : {i : V // i.val.isRight} → FinitePlace F
  atPlace : ∀ i, i.val.val = Sum.inr (place i)
  row : ∀ i, (M.locus (.inr (place i))).regular
  test : ∀ i, (A (.inr (place i))).Test
  arch : InfiniteData.regular (fun w => M.locus (.inl w))
  joint : A.infinite.Test

theorem Ambient.mem (U : Ambient M V) (i) : Sum.inr (U.place i) ∈ V :=
  U.atPlace i ▸ i.val.property

def Ambient.index (U : Ambient M V) (i : {i : V // i.val.isRight}) : {i : V // i.val.isRight} :=
  ⟨⟨.inr (U.place i),U.mem i⟩,by simp⟩

theorem Ambient.index_eq (U : Ambient M V) (i) : U.index i = i :=
  Subtype.ext (Subtype.ext (U.atPlace i).symm)

/-- Input at a finite place, expressed before calculating the orbital integrals. -/
structure FiniteDescent (P : HaarFamily W V) (δ : ζ.RegularStableClass V)
    (N : PlaceMatching c d) (M : PlaceMatching a b) (x : G.Points V)
    {w : FinitePlace F} (hw : Sum.inr w ∈ V) (q : (M.locus (.inr w)).regular)
    (f : (A (.inr w)).Test) (φ : ((P.measuredPlaces K frame hζ).places.tests ⟨.inr w,hw⟩).Test)
    where
  z : (N.locus (.inr w)).regular
  lift : OrbitMap N M (.inr w) z q
  row : MeasuredRow lift
  u : (C (.inr w)).Test
  g : (D (.inr w)).Test
  constantTerm : row.ConstantTerm f u
  matched : N.family.MatchesLocal (some w) u g
  k : ℂ
  r : ℂˣ
  factor : row.FactorLaw k r
  component : (D (.inr w)).C z.val.1 = (G.localGroup (.inr w)).component (x.1 ⟨.inr w,hw⟩)
  point : componentPoint (G := G) (w := (⟨.inr w,hw⟩ : V)) component z.val.2.val =
    atPlace ⟨.inr w,hw⟩ x
  measures : P.TargetMeasures δ (w := (⟨.inr w,hw⟩ : V)) component
    (d.atPlace (.inr w)).toOrbitalInputs
  target : ∀ y, (P.measuredPlaces K frame hζ).places.embed ⟨.inr w,hw⟩ φ
    (componentPoint (G := G) (w := (⟨.inr w,hw⟩ : V)) component y) =
      k * (D (.inr w)).eval z.val.1 y g

/-- Input at infinity for a single joint test. -/
structure JointDescent (P : HaarFamily W V) (δ : ζ.RegularStableClass V)
    (N : PlaceMatching c d) (M : PlaceMatching a b) (x : G.Points V)
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (q : InfiniteData.regular (fun w => M.locus (.inl w))) (f : A.infinite.Test)
    {φ : (P.measuredPlaces K frame hζ).fullSpace} (J : (P.measuredPlaces K frame hζ).JointTest φ)
    where
  z : InfiniteData.regular (fun w => N.locus (.inl w))
  lift : ∀ w, OrbitMap N M (.inl w) (InfiniteData.localRow z w) (InfiniteData.localRow q w)
  row : ∀ w, MeasuredRow (lift w)
  u : C.infinite.Test
  g : D.infinite.Test
  continuous : ∀ l, Continuous (f l).val
  constantTerm : MeasuredRow.JointConstantTerm row f u
  matched : N.family.MatchesLocal none u g
  k : InfinitePlace F → ℂ
  r : InfinitePlace F → ℂˣ
  factor : ∀ w, (row w).FactorLaw (k w) (r w)
  component : ∀ w, (D (.inl w)).C (z.val w).1 =
    (G.localGroup (.inl w)).component (x.1 (archPlace hV w).val)
  point : ∀ w, componentPoint (G := G) (w := (archPlace hV w).val) (component w)
    (z.val w).2.val = atPlace (archPlace hV w).val x
  measures : ∀ w, P.TargetMeasures δ (w := (archPlace hV w).val) (component w)
    (d.atPlace (.inl w)).toOrbitalInputs
  target : J.OnTuple hV (B := D.infinite) (j := fun w => (z.val w).1)
    (x := x) component g (∏ w, k w)

structure MeasuredDescent (P : HaarFamily W V) (δ : ζ.RegularStableClass V)
    (N : PlaceMatching c d) (U : Ambient M V) (x : G.Points V)
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    {φ : (P.measuredPlaces K frame hζ).fullSpace} (J : (P.measuredPlaces K frame hζ).JointTest φ)
    where
  finite : ∀ i, FiniteDescent (K := K) (frame := frame) (hζ := hζ)
    P δ N M x (U.mem i) (U.row i) (U.test i) (J.finite (U.index i))
  joint : JointDescent P δ N M x hV U.arch U.joint J

private def relabel {w : FinitePlace F} {q : (M.locus (.inr w)).regular}
    {f : (A (.inr w)).Test} {l : Factors δ} {i j : {i : V // i.val.isRight}}
    (p : FinitePath N M w q f (l.finite i)) (he : i = j) :
    FinitePath N M w q f (l.finite j) where
  z := p.z
  J := p.J
  u := p.u
  g := p.g
  matched := p.matched
  source := p.source
  classes := he ▸ p.classes
  target := by subst j; exact p.target

namespace MeasuredDescent

variable {U : Ambient M V} {φ ψ : (P.measuredPlaces K frame hζ).fullSpace}
    {J : (P.measuredPlaces K frame hζ).JointTest φ}
    {J' : (P.measuredPlaces K frame hζ).JointTest ψ}
    {o o' : ↥δ.orbits} {X : (P.measuredPlaces K frame hζ).FactorChoice δ}
    (L : MeasuredDescent P δ N U x T.arch J) (R : MeasuredDescent P δ Q U y T.arch J')

def finitePath (hw : P.OnLifts S) (hx : x ∈ o.val.val) (ha : X.OverPoint x) (i) :
    FinitePath N M (U.place i) (U.row i) (U.test i) ((J.integrals X).finite i) := by
  let l := L.finite i
  refine relabel (i := U.index i) ?_ (U.index_eq i)
  exact MeasuredRow.finitePath T.arch (U.mem i) l.row ha hx l.constantTerm l.matched
    l.k l.r l.factor l.component l.point (l.measures.factor hw X) (J.finite (U.index i)) l.target

def jointPath (hw : P.OnLifts S) (hx : x ∈ o.val.val) (ha : X.OverPoint x) :
    JointPath N M U.arch U.joint (fun t : Selected T.arch δ x =>
      ((J.onPiece T.arch x.1).integrals X).joint t.val) := by
  let l := L.joint
  exact MeasuredRow.jointPath l.row T.arch (J.onPiece T.arch x.1) ha hx l.continuous
    l.constantTerm l.matched l.k l.r l.factor l.component l.point
    (fun w => (l.measures w).factor hw X) (JointTest.OnTuple.onPiece T.arch J l.target)

def paths (hw : P.OnLifts S) (hx : x ∈ o.val.val) (hy : y ∈ o'.val.val)
    (ha : X.OverPoint x) (hb : X.OverPoint y) :
    Factors.ComponentPaths T.arch N Q M x y ((J.onPiece T.arch x.1).integrals X)
      ((J'.onPiece T.arch y.1).integrals X) where
  place := U.place
  atPlace := U.atPlace
  row := U.row
  test := U.test
  left := L.finitePath hw hx ha
  right := R.finitePath hw hy hb
  arch := U.arch
  joint := U.joint
  infLeft := L.jointPath hw hx ha
  infRight := R.jointPath hw hy hb

section
variable {hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V}
    (L : MeasuredDescent P δ N U x hV J) (R : MeasuredDescent P δ Q U y hV J')

def finiteChange (i : {i : V // i.val.isRight}) :=
  let l := L.finite i
  l.row.change l.k l.r l.factor

def infiniteChange (w : InfinitePlace F) :=
  let l := L.joint
  (l.row w).change (l.k w) (l.r w) (l.factor w)

/-- This identity uses only row factors and orbital scales. In particular
it is independent of the transversals used to calculate the integrals. -/
def Balanced : Prop :=
  ∀ (p : ∀ i, (L.finiteChange i).Pair (R.finiteChange i))
    (s : ∀ w, (L.infiniteChange w).Pair (R.infiniteChange w)),
    (∏ i, (L.finiteChange i).weight (p i).left) * (∏ w, (L.infiniteChange w).weight (s w).left) =
    (∏ i, (R.finiteChange i).weight (p i).right) * (∏ w, (R.infiniteChange w).weight (s w).right)

end

theorem pairedAt (hw : P.OnLifts S) (hx : x ∈ o.val.val) (hy : y ∈ o'.val.val)
    (hb : L.Balanced R) (ha : X.OverPoint x) (ha' : X.OverPoint y) :
    J.PairedAt J' T.arch x y X :=
  ⟨A,B,C,D,E,H,a,b,c,d,e,h,M,N,Q,L.paths R hw hx hy ha ha',hb⟩

theorem paired (hw : P.OnLifts S) (σ : Equiv.Perm ↥(S.lifts δ).represented)
    (U : ↥(S.lifts δ).represented → Ambient M V)
    (l : ∀ i, MeasuredDescent P δ N (U i) ((S.lifts δ).pointOf i) T.arch J)
    (r : ∀ i, MeasuredDescent P δ Q (U i) ((S.lifts δ).pointOf (σ i)) T.arch J')
    (hb : ∀ i, (l i).Balanced (r i)) :
    J.Paired J' T.arch (S.lifts δ) :=
  ⟨σ,fun i _ => (l i).pairedAt (r i) hw ((S.lifts δ).pointOf_mem i)
    ((S.lifts δ).pointOf_mem (σ i)) (hb i)⟩

end MeasuredDescent
end Langlands.Stabilization.Geometric.RegularOrbit
