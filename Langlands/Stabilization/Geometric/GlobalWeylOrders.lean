import Langlands.Stabilization.Geometric.GlobalWeylFamily
import Langlands.Stabilization.Geometric.GlobalKernelDescent

/-! # Transfer orders on the common family of global Weyl orbits -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace Langlands.Stabilization.Geometric.CoefficientCase.StableLevel.LeviLists.Original

open IdentityAuxiliaries

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {q : FinitePlace F} {R : StableLevel A p S} {Y : R.LeviLists} {D : Y.Original}
    {H : A.IdentityAuxiliaries p} {K : ∀ e, StableLevel (H.aux e) (H.q e) S}

/-- Propagate invariant data from the base without normalizing the lifts
of either Weyl orbit. -/
theorem Relative.invariant {b : D.Classes} (P : D.Relative b) {B : Type*} (f : R.Position → B)
    (hf : ∀ (w : D.W) (x : Y.Old), f (Y.old D.level (w • x)) = f (Y.old D.level x))
    (z : P.inner.levis.Orbit × P.ambient.relative.Orbit) : f (P.transport.fibre.index z) = f P.base := by
  have he (y : P.inner.levis.Orbit × P.ambient.relative.Orbit) :
      f (P.transport.fibre.index y) = f (Y.old D.level b.out) :=
    (congrArg f (P.translated y)).trans (hf _ _)
  exact (he z).trans (he (P.inner.levis.base,P.ambient.relative.base)).symm

namespace Comparison

variable (C : D.Comparison q (H.FlagPosition R K))

def markedFlag (b : D.Classes) (i : (C.row b).ι.Classes) : H.FlagPosition R K :=
  (C.marks b i).index ((C.row b).T.prime i).levis.point

def entry (b : D.Classes) (i : (C.row b).ι.Classes) : Option A.C.proper.reps.Index :=
  groupDatum (C.markedFlag b i)

/-- Calibration at one pair per class, with Weyl invariance on the two
lists before choosing orbit coordinates. -/
structure Normalization where
  full : A.C.proper.GlobalWeights
  sub : ∀ j, (R.X.atLevi j).C.proper.GlobalWeights
  original : ∀ b, R.ordersAt (C.relative b).base.1 = (C.relative b).inner.orders
  prime : ∀ b i, H.flagOrdersAt R K (C.markedFlag b i) = ((C.row b).T.prime i).orders
  leviMove : ∀ (w : D.W) (x : Y.Old),
    let z := Y.old D.level (w • x)
    let y := Y.old D.level x
    R.ordersAt z.1 = R.ordersAt y.1 ∧ (sub z.1).orders z.2 = (sub y.1).orders y.2
  flagMove : ∀ b i x, let z := (C.marks b i).index x
    H.flagOrdersAt R K z = H.flagOrdersAt R K (C.markedFlag b i) ∧ groupDatum z = C.entry b i
  leviCentre : ∀ b, let z := (C.relative b).base
    (R.X.atLevi z.1).C.proper.IdentifiesCentre (C.row b).J.M.L (C.row b).J.D.datum.group z.2
  leviOuter : ∀ b, let z := (C.relative b).base
    Nonempty ((R.X.atLevi z.1).C.proper.outerAt z.2 ≃ (C.row b).T.restrict.ker)
  groupCentre : ∀ b i, A.C.proper.IdentifiesCentre (C.row b).J.ambientL
    ((C.row b).ι.selected i).val.group (C.entry b i)
  groupOuter : ∀ b i, Nonempty (A.C.proper.outerAt (C.entry b i) ≃ ((C.row b).ι.datum i).datum.Out)
  kernel : ∀ b, let z := (C.relative b).base
    ((sub z.1).orders z.2).kernel = (C.row b).T.kernelRatio
  restriction : ∀ b i, let z := (C.relative b).base
    ∃ c d, CentreCharacters.Restricts (full.centres c (C.entry b i)) ((sub z.1).centres d z.2)

namespace Normalization

variable {C} (N : C.Normalization)

include N in
theorem original_orders (z : C.family.LeviPositions) :
    R.ordersAt (C.actions.productIndex z).1 = (C.family.inner z.1).orders :=
  ((C.relative z.1).invariant (fun x => R.ordersAt x.1) (fun w x => (N.leviMove w x).1) z.2).trans
    (N.original z.1)

include N in
theorem prime_orders (z : C.family.GroupPositions) :
    H.flagOrdersAt R K (C.actions.flagIndex z) = (C.family.pair z.1.1 z.1.2).prime.orders := by
  obtain ⟨x,hx⟩ := C.flag_at z
  rw [hx]
  exact (N.flagMove z.1.1 z.1.2 x).1.trans (N.prime _ _)

include N in
theorem datum (z : C.family.GroupPositions) :
    groupDatum (C.actions.flagIndex z) = C.entry z.1.1 z.1.2 := by
  obtain ⟨x,hx⟩ := C.flag_at z
  rw [hx]
  exact (N.flagMove z.1.1 z.1.2 x).2

theorem descent (z : C.family.LeviPositions) (i : C.family.Over z.1) :
    let P := C.family.pair z.1 i
    let a := C.actions.productIndex z
    (N.sub a.1).orders a.2 = ⟨P.kernelRatio,P.centerR,Nat.card P.restrict.ker⟩ := by
  refine Eq.trans ((C.relative z.1).invariant (fun x => (N.sub x.1).orders x.2)
    (fun w x => (N.leviMove w x).2) z.2) ?_
  exact (N.sub _).orders_eq _ (N.leviCentre z.1) (N.leviOuter z.1) (N.kernel z.1)

theorem ratio (b : D.Classes) (i : (C.row b).ι.Classes) :
    (N.full.orders (C.entry b i)).kernel = (C.row b).T.kernelRatio :=
  (N.full.kernel_descent (N.sub (C.relative b).base.1) _ (C.relative b).base.2
    (N.restriction b i)).trans (N.kernel b)

theorem ambient (z : C.family.GroupPositions) :
    let P := C.family.pair z.1.1 z.1.2
    N.full.orders (groupDatum (C.actions.flagIndex z)) = ⟨P.kernelRatio,P.centerG,Nat.card P.outer.group⟩ := by
  rw [N.datum z]
  exact N.full.orders_eq _ (N.groupCentre z.1.1 z.1.2) (N.groupOuter _ _) (N.ratio _ _)

def positions : H.OrbitPositions R K :=
  OrbitPositions.ofWeights C.family C.actions.productIndex C.actions.flagIndex N.full N.sub
    N.original_orders N.prime_orders N.ambient N.descent

def orders : N.positions.GlobalOrders where
  full := N.full
  sub := N.sub
  ambient := N.ambient
  descent := N.descent

theorem atFlag (b : D.Classes) (i : (C.row b).ι.Classes) :
    A.C.proper.IdentifiesCentre (C.row b).J.ambientL ((C.row b).T.actions.base i).val.group
      (groupDatum (N.positions.group ⟨⟨b,i⟩,(N.positions.E.flagBase ⟨b,i⟩).2⟩)) := by
  let z : C.family.GroupPositions := ⟨⟨b,i⟩,(C.family.flagBase ⟨b,i⟩).2⟩
  exact (N.datum z).symm ▸ N.groupCentre b i

end Normalization
end Comparison
end Langlands.Stabilization.Geometric.CoefficientCase.StableLevel.LeviLists.Original
