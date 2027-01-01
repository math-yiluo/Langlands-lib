import Langlands.Stabilization.Geometric.UnipotentTargetPaths

/-! # Comparing the two orders of transfer and parabolic restriction -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.RegularOrbit

open GeometricTests LeviMeasuredPlaces TransferRow
attribute [local instance] Component.pointTopology partTopology

variable {F : Type} [Field F] [NumberField F] {A B C D E : PlaceTests F}
    {a : A.Source} {b : B.Target} {c : C.Source} {d : D.Target} {e : E.Target}
    {M : PlaceMatching a b} {N : PlaceMatching c d}
    {G : GlobalKGroup F} {W : GlobalCentralTorus G} {ζ : W.Character}
    {V : Finset (Place F)} {δ : ζ.RegularStableClass V}
    {K : ArchCompact W V} {frame : V → HaarFrame.{0}} {hζ : ζ.IsUnitary}
    {P : HaarFamily W V} {T : GeometricTests ζ V} {Z : DistributionBasis ζ V T}
    {S : Z.RegularNormalization} {x y : G.Points V}
    {l : Reference N V} {m : Reference M V} {u : l.Adjustment m}

theorem Reference.Adjustment.prod_change (u : l.Adjustment m) :
    (∏ v ∈ V, u.χ v * l.base v / m.base v) = 1 := by
  rw [Finset.prod_div_distrib,Finset.prod_mul_distrib,u.product,l.product,m.product]
  rw [div_eq_one,div_eq_mul_inv,mul_right_comm,mul_inv_cancel,one_mul]

theorem Factors.ComponentPaths.productLaw_of_normal {H I : PlaceTests F} {h : H.Source} {i : I.Target}
    {Q : PlaceMatching h i} {hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V} {s t : Factors δ}
    (R : Factors.ComponentPaths hV Q N M x y s t)
    (hn : (∏ j, (R.left j).J.r) * (∏ w, (R.infLeft.J w).r) =
      (∏ j, (R.right j).J.r) * (∏ w, (R.infRight.J w).r)) : R.ProductLaw := by
  intro p q
  have he := congrArg Units.val hn
  simp only [Units.val_mul,Units.coe_prod] at he
  simp only [RowChange.Pair.left_weight,RowChange.Pair.right_weight,Finset.prod_mul_distrib]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (∏ j, ((R.right j).J.r : ℂ)),he]

/-- Data at one finite place for restriction of the transferred test. -/
structure TargetFinite (P : HaarFamily W V) (δ : ζ.RegularStableClass V)
    (e : E.Target) (M : PlaceMatching a b) (x : G.Points V)
    {w : FinitePlace F} (hw : Sum.inr w ∈ V) (q : (M.locus (.inr w)).regular)
    (f : (A (.inr w)).Test) (φ : ((P.measuredPlaces K frame hζ).places.tests ⟨.inr w,hw⟩).Test)
    (r : ℂˣ) where
  z : (E (.inr w)).Index
  data : TargetLevi (e.atPlace (.inr w)) (b.atPlace (.inr w)) z q.val
  g : (B (.inr w)).Test
  u : (E (.inr w)).Test
  matched : M.family.MatchesLocal (some w) f g
  constantTerm : ∀ y, (E (.inr w)).eval z.1 y u = data.chart.constant g y
  component : (E (.inr w)).C z.1 = (G.localGroup (.inr w)).component (x.1 ⟨.inr w,hw⟩)
  point : componentPoint (G := G) (w := (⟨.inr w,hw⟩ : V)) component z.2.val = atPlace ⟨.inr w,hw⟩ x
  measures : P.TargetMeasures δ (w := (⟨.inr w,hw⟩ : V)) component (e.atPlace (.inr w)).toOrbitalInputs
  target : ∀ y, (P.measuredPlaces K frame hζ).places.embed ⟨.inr w,hw⟩ φ
    (componentPoint (G := G) (w := (⟨.inr w,hw⟩ : V)) component y) =
      ((r : ℂ) * ((E (.inr w)).weight z.1 z.2 : ℂ)) * (E (.inr w)).eval z.1 y u

/-- One joint transfer and one joint constant term at the infinite places. -/
structure TargetJoint (P : HaarFamily W V) (δ : ζ.RegularStableClass V)
    (e : E.Target) (M : PlaceMatching a b) (x : G.Points V)
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (q : InfiniteData.regular (fun w => M.locus (.inl w))) (f : A.infinite.Test)
    {φ : (P.measuredPlaces K frame hζ).fullSpace} (J : (P.measuredPlaces K frame hζ).JointTest φ)
    (r : InfinitePlace F → ℂˣ) where
  z : E.infinite.Index
  data : ∀ w, TargetLevi (e.atPlace (.inl w)) (b.atPlace (.inl w)) (z w) (q.val w)
  g : B.infinite.Test
  u : E.infinite.Test
  matched : M.family.MatchesLocal none f g
  continuous : Continuous (g (fun w => (q.val w).1)).val
  constantTerm : ∀ y, (u (fun w => (z w).1)).val y = Parabolic.jointConstant
    (C := E.infinite) (A := B.infinite) (j := fun w => (z w).1) (l := fun w => (q.val w).1)
      (fun w => (data w).chart) g y
  component : ∀ w, (E (.inl w)).C (z w).1 =
    (G.localGroup (.inl w)).component (x.1 (archPlace hV w).val)
  point : ∀ w, componentPoint (G := G) (w := (archPlace hV w).val) (component w) (z w).2.val =
    atPlace (archPlace hV w).val x
  measures : ∀ w, P.TargetMeasures δ (w := (archPlace hV w).val) (component w)
    (e.atPlace (.inl w)).toOrbitalInputs
  target : J.OnTuple hV (B := E.infinite) (j := fun w => (z w).1) (x := x) component u
    (∏ w, (r w : ℂ) * ((E (.inl w)).weight (z w).1 (z w).2 : ℂ))

structure TargetDescent (P : HaarFamily W V) (δ : ζ.RegularStableClass V)
    (e : E.Target) (U : Ambient M V) (x : G.Points V)
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    {φ : (P.measuredPlaces K frame hζ).fullSpace} (J : (P.measuredPlaces K frame hζ).JointTest φ)
    where
  r : Place F → ℂˣ
  product : (∏ v ∈ V, r v) = 1
  finite : ∀ j, TargetFinite (K := K) (frame := frame) (hζ := hζ) P δ e M x (U.mem j)
    (U.row j) (U.test j) (J.finite (U.index j)) (r (.inr (U.place j)))
  joint : TargetJoint P δ e M x hV U.arch U.joint J (fun w => r (.inl w))

variable {U : Ambient M V} {φ ψ : (P.measuredPlaces K frame hζ).fullSpace}
    {J : (P.measuredPlaces K frame hζ).JointTest φ}
    {J' : (P.measuredPlaces K frame hζ).JointTest ψ}

namespace TargetDescent

private def reindex {w : FinitePlace F} {q : (M.locus (.inr w)).regular} {f : (A (.inr w)).Test}
    {s : Factors δ} {i j : {i : V // i.val.isRight}}
    (p : FinitePath M M w q f (s.finite i)) (he : i = j) : FinitePath M M w q f (s.finite j) where
  z := p.z
  J := p.J
  u := p.u
  g := p.g
  matched := p.matched
  source := p.source
  classes := he ▸ p.classes
  target := by subst j; exact p.target

variable {o o' : ↥δ.orbits} {X : (P.measuredPlaces K frame hζ).FactorChoice δ}
    (L : TargetDescent P δ e U x T.arch J) (R : NormalizedDescent P δ u U y T.arch J')

def finitePath (hw : P.OnLifts S) (hx : x ∈ o.val.val) (ha : X.OverPoint x) (i) :
    FinitePath M M (U.place i) (U.row i) (U.test i) ((J.integrals X).finite i) := by
  let t := L.finite i
  refine reindex (i := U.index i) ?_ (U.index_eq i)
  exact TargetLevi.finitePath T.arch (U.mem i) t.data ha hx t.matched t.constantTerm (L.r (.inr (U.place i)))
    t.component t.point (t.measures.factor hw X) (J.finite (U.index i)) t.target

def jointPath (hw : P.OnLifts S) (hx : x ∈ o.val.val) (ha : X.OverPoint x) :
    JointPath M M U.arch U.joint (fun t : Selected T.arch δ x =>
      ((J.onPiece T.arch x.1).integrals X).joint t.val) := by
  let t := L.joint
  exact TargetLevi.jointPath T.arch t.data (J.onPiece T.arch x.1) ha hx t.matched
    t.continuous t.constantTerm (fun w => L.r (.inl w)) t.component t.point (fun w => (t.measures w).factor hw X)
    (JointTest.OnTuple.onPiece T.arch J t.target)

def paths (hw : P.OnLifts S) (hx : x ∈ o.val.val) (hy : y ∈ o'.val.val)
    (ha : X.OverPoint x) (hb : X.OverPoint y) :
    Factors.ComponentPaths T.arch M N M x y ((J.onPiece T.arch x.1).integrals X)
      ((J'.onPiece T.arch y.1).integrals X) where
  place := U.place
  atPlace := U.atPlace
  row := U.row
  test := U.test
  left := L.finitePath hw hx ha
  right := R.measured.finitePath hw hy hb
  arch := U.arch
  joint := U.joint
  infLeft := L.jointPath hw hx ha
  infRight := R.measured.jointPath hw hy hb

include L R in
theorem pairedAt (hw : P.OnLifts S) (hx : x ∈ o.val.val) (hy : y ∈ o'.val.val)
    (ha : X.OverPoint x) (hb : X.OverPoint y) : J.PairedAt J' T.arch x y X := by
  refine ⟨A,B,A,B,C,D,a,b,a,b,c,d,M,M,N,L.paths R hw hx hy ha hb,?_⟩
  apply Factors.ComponentPaths.productLaw_of_normal
  exact ((U.prod_places T.arch L.r).trans L.product).trans
    ((U.prod_places T.arch (fun v => u.χ v * l.base v / m.base v)).trans u.prod_change).symm

end TargetDescent

/-- The first test comes from restriction on the target, the second from
restriction on the source. Both use the same ambient input. -/
def MixedDescent (J : (P.measuredPlaces K frame hζ).JointTest φ)
    (J' : (P.measuredPlaces K frame hζ).JointTest ψ)
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (δ : ζ.RegularStableClass V)
    (x y : G.Points V) : Prop :=
  ∃ (A B C D E : PlaceTests F) (a : A.Source) (b : B.Target) (c : C.Source)
    (d : D.Target) (e : E.Target) (M : PlaceMatching a b) (N : PlaceMatching c d)
    (m : Reference M V) (l : Reference N V) (u : l.Adjustment m) (U : Ambient M V),
    Nonempty (TargetDescent P δ e U x hV J) ∧
    Nonempty (NormalizedDescent P δ u U y hV J')

theorem MixedDescent.paired (hw : P.OnLifts S) (σ : Equiv.Perm ↥(S.lifts δ).represented)
    (h : ∀ i, MixedDescent J J' T.arch δ ((S.lifts δ).pointOf i)
      ((S.lifts δ).pointOf (σ i))) :
    J.Paired J' T.arch (S.lifts δ) := by
  refine ⟨σ,?_⟩
  intro i X ha hb
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨L⟩,⟨R⟩⟩ := h i
  exact L.pairedAt R hw ((S.lifts δ).pointOf_mem i)
    ((S.lifts δ).pointOf_mem (σ i)) ha hb

theorem MixedDescent.mem_comparisonSpan (hw : P.OnLifts S)
    (σ : Equiv.Perm ↥(S.lifts δ).represented)
    (h : ∀ i, MixedDescent J J' T.arch δ ((S.lifts δ).pointOf i)
      ((S.lifts δ).pointOf (σ i)))
    (hf : (P.measuredPlaces K frame hζ).restrictHeight φ ∈ T.space)
    (hg : (P.measuredPlaces K frame hζ).restrictHeight ψ ∈ T.space)
    {s t : T.space} (hs : s - ⟨_,hf⟩ ∈ Z.stablyNull) (ht : t - ⟨_,hg⟩ ∈ Z.stablyNull) :
    s - t ∈ P.comparisonSpan K frame hζ S δ :=
  HaarFamily.mem_comparisonSpan hf hg (MixedDescent.paired hw σ h) hs ht

end Langlands.Stabilization.Geometric.RegularOrbit
