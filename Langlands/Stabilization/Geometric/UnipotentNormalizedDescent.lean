import Langlands.Stabilization.Geometric.UnipotentRowAdjustments

/-! # Measured descent with normalized source weights and relative factors -/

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

variable {l : Reference N V} {r : Reference Q V} {m : Reference M V}
    {u : l.Adjustment m} {u' : r.Adjustment m}

section Local
variable {v : Place F} {z : (N.locus v).regular} {q : (M.locus v).regular}
    {z' : (Q.locus v).regular}

/-- A measured lift on which the parabolic Jacobian and root factor account
for the change of source weight. The multiplier compares relative factors. -/
structure NormalizedRow (u : l.Adjustment m) (z : (N.locus v).regular)
    (q : (M.locus v).regular) where
  lift : OrbitMap N M v z q
  row : MeasuredRow lift
  weight : ∀ p hp, (A v).weight (lift.lift p hp).1 (lift.lift p hp).2 =
    (C v).weight p.1 p.2 * ((row.chart p hp).root p.2.val * (row.jac p hp : ℝ))
  t : ℂ
  along : u.Along lift t

namespace NormalizedRow
variable (L : NormalizedRow u z q) (R : NormalizedRow u' z' q)

def scalar : ℂ := L.t * ((D v).weight z.val.1 z.val.2 : ℂ)

theorem factor : L.row.FactorLaw L.scalar (u.χ v * l.base v / m.base v) :=
  L.row.factorLaw_relative l m L.t (u.χ v) L.weight L.along

def change := L.row.change L.scalar _ L.factor

theorem pair (p : L.change.Pair R.change) :
    L.change.relativeWeight l p.left p.hl =
      R.change.relativeWeight r p.right p.hr * ((u.trans u'.symm).χ v : ℂ) := by
  refine (L.row.relativeWeight_change l L.t _ L.factor _ p.hl (L.weight _ p.hl)).trans ?_
  refine (L.along.pair R.along p.hl p.hr p.same).trans ?_
  exact congrArg (· * ((u.trans u'.symm).χ v : ℂ))
    (R.row.relativeWeight_change r R.t _ R.factor _ p.hr (R.weight _ p.hr)).symm

end NormalizedRow
end Local

/-- Input at a finite place, expressed before calculating the orbital integrals. -/
structure NormalizedFinite (P : HaarFamily W V) (δ : ζ.RegularStableClass V)
    (adj : l.Adjustment m) (x : G.Points V)
    {w : FinitePlace F} (hw : Sum.inr w ∈ V) (q : (M.locus (.inr w)).regular)
    (f : (A (.inr w)).Test) (φ : ((P.measuredPlaces K frame hζ).places.tests ⟨.inr w,hw⟩).Test)
    where
  z : (N.locus (.inr w)).regular
  data : NormalizedRow adj z q
  u : (C (.inr w)).Test
  g : (D (.inr w)).Test
  constantTerm : data.row.ConstantTerm f u
  matched : N.family.MatchesLocal (some w) u g
  component : (D (.inr w)).C z.val.1 = (G.localGroup (.inr w)).component (x.1 ⟨.inr w,hw⟩)
  point : componentPoint (G := G) (w := (⟨.inr w,hw⟩ : V)) component z.val.2.val =
    atPlace ⟨.inr w,hw⟩ x
  measures : P.TargetMeasures δ (w := (⟨.inr w,hw⟩ : V)) component
    (d.atPlace (.inr w)).toOrbitalInputs
  target : ∀ y, (P.measuredPlaces K frame hζ).places.embed ⟨.inr w,hw⟩ φ
    (componentPoint (G := G) (w := (⟨.inr w,hw⟩ : V)) component y) =
      data.scalar * (D (.inr w)).eval z.val.1 y g

/-- Input at infinity for a single joint test. -/
structure NormalizedJoint (P : HaarFamily W V) (δ : ζ.RegularStableClass V)
    (adj : l.Adjustment m) (x : G.Points V)
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (q : InfiniteData.regular (fun w => M.locus (.inl w))) (f : A.infinite.Test)
    {φ : (P.measuredPlaces K frame hζ).fullSpace} (J : (P.measuredPlaces K frame hζ).JointTest φ)
    where
  z : InfiniteData.regular (fun w => N.locus (.inl w))
  data : ∀ w, NormalizedRow adj (InfiniteData.localRow z w) (InfiniteData.localRow q w)
  u : C.infinite.Test
  g : D.infinite.Test
  continuous : ∀ l, Continuous (f l).val
  constantTerm : MeasuredRow.JointConstantTerm (fun w => (data w).row) f u
  matched : N.family.MatchesLocal none u g
  component : ∀ w, (D (.inl w)).C (z.val w).1 =
    (G.localGroup (.inl w)).component (x.1 (archPlace hV w).val)
  point : ∀ w, componentPoint (G := G) (w := (archPlace hV w).val) (component w)
    (z.val w).2.val = atPlace (archPlace hV w).val x
  measures : ∀ w, P.TargetMeasures δ (w := (archPlace hV w).val) (component w)
    (d.atPlace (.inl w)).toOrbitalInputs
  target : J.OnTuple hV (B := D.infinite) (j := fun w => (z.val w).1)
    (x := x) component g (∏ w, (data w).scalar)

structure NormalizedDescent (P : HaarFamily W V) (δ : ζ.RegularStableClass V)
    (adj : l.Adjustment m) (U : Ambient M V) (x : G.Points V)
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    {φ : (P.measuredPlaces K frame hζ).fullSpace} (J : (P.measuredPlaces K frame hζ).JointTest φ)
    where
  finite : ∀ i, NormalizedFinite (K := K) (frame := frame) (hζ := hζ)
    P δ adj x (U.mem i) (U.row i) (U.test i) (J.finite (U.index i))
  joint : NormalizedJoint P δ adj x hV U.arch U.joint J

namespace NormalizedDescent

variable {U : Ambient M V} {φ ψ : (P.measuredPlaces K frame hζ).fullSpace}
    {J : (P.measuredPlaces K frame hζ).JointTest φ}
    {J' : (P.measuredPlaces K frame hζ).JointTest ψ}
    {hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V}
    (L : NormalizedDescent P δ u U x hV J) (R : NormalizedDescent P δ u' U y hV J')

def measured : MeasuredDescent P δ N U x hV J where
  finite i :=
    let f := L.finite i
    ⟨f.z, f.data.lift, f.data.row, f.u, f.g, f.constantTerm, f.matched,
      f.data.scalar, _, f.data.factor, f.component, f.point, f.measures, f.target⟩
  joint :=
    let g := L.joint
    ⟨g.z, fun w => (g.data w).lift, fun w => (g.data w).row, g.u, g.g, g.continuous,
      g.constantTerm, g.matched, fun w => (g.data w).scalar, _, fun w => (g.data w).factor,
      g.component, g.point, g.measures, g.target⟩

theorem balanced : L.measured.Balanced R.measured :=
  L.measured.balanced_of_relative R.measured l r _ (u.trans u'.symm).product
    (fun i p => (L.finite i).data.pair (R.finite i).data p)
    (fun w p => (L.joint.data w).pair (R.joint.data w) p)

end NormalizedDescent

variable {φ ψ : (P.measuredPlaces K frame hζ).fullSpace}
    {J : (P.measuredPlaces K frame hζ).JointTest φ}
    {J' : (P.measuredPlaces K frame hζ).JointTest ψ}

/-- The comparison on one pair of represented components can have its own
transfer data and reference points. -/
def CommonDescent (J : (P.measuredPlaces K frame hζ).JointTest φ)
    (J' : (P.measuredPlaces K frame hζ).JointTest ψ)
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (δ : ζ.RegularStableClass V)
    (x y : G.Points V) : Prop :=
  ∃ (A B C D E H : PlaceTests F) (a : A.Source) (b : B.Target) (c : C.Source)
    (d : D.Target) (e : E.Source) (h : H.Target)
    (M : PlaceMatching a b) (N : PlaceMatching c d) (Q : PlaceMatching e h)
    (m : Reference M V) (l : Reference N V) (r : Reference Q V)
    (u : l.Adjustment m) (u' : r.Adjustment m) (U : Ambient M V),
    Nonempty (NormalizedDescent P δ u U x hV J) ∧
    Nonempty (NormalizedDescent P δ u' U y hV J')

theorem CommonDescent.paired (hw : P.OnLifts S) (σ : Equiv.Perm ↥(S.lifts δ).represented)
    (h : ∀ i, CommonDescent J J' T.arch δ ((S.lifts δ).pointOf i)
      ((S.lifts δ).pointOf (σ i))) :
    J.Paired J' T.arch (S.lifts δ) := by
  refine ⟨σ,?_⟩
  intro i X ha hb
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨L⟩,⟨R⟩⟩ := h i
  exact L.measured.pairedAt R.measured hw ((S.lifts δ).pointOf_mem i)
    ((S.lifts δ).pointOf_mem (σ i)) (L.balanced R) ha hb

theorem CommonDescent.mem_comparisonSpan (hw : P.OnLifts S)
    (σ : Equiv.Perm ↥(S.lifts δ).represented)
    (h : ∀ i, CommonDescent J J' T.arch δ ((S.lifts δ).pointOf i)
      ((S.lifts δ).pointOf (σ i)))
    (hf : (P.measuredPlaces K frame hζ).restrictHeight φ ∈ T.space)
    (hg : (P.measuredPlaces K frame hζ).restrictHeight ψ ∈ T.space)
    {s t : T.space} (hs : s - ⟨_,hf⟩ ∈ Z.stablyNull) (ht : t - ⟨_,hg⟩ ∈ Z.stablyNull) :
    s - t ∈ P.comparisonSpan K frame hζ S δ :=
  HaarFamily.mem_comparisonSpan hf hg (CommonDescent.paired hw σ h) hs ht

end Langlands.Stabilization.Geometric.RegularOrbit
