import Langlands.Stabilization.Geometric.SingletonLeviModel
import Langlands.Stabilization.Geometric.MeasuredTransferRows
import Langlands.Stabilization.Geometric.UnipotentBlockPositions

/-! # Arithmetic extension rows at a single finite place -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace Langlands.Stabilization.Geometric

open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Coefficient CoefficientCase
open UnramifiedLeviSystem

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A B : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {q : FinitePlace F} {C : CoefficientSystem.{0,0,0,0} F} {X : C.Resolved}
    {U : UnramifiedLeviSystem.{0,0,0}} {a : U.Pair} {m : U.Datum a}

/-- Arithmetic realization of an aggregate row for an ambient group and
one of its Levis, with the central character of that Levi. -/
structure ArithmeticRow (A B : CoefficientCase.{0,0,0,0} F) (q : FinitePlace F)
    (U : UnramifiedLeviSystem.{0,0,0}) (a : U.Pair) (m : U.Datum a) where
  G : Setting F
  ambient : G.G = A.G
  M : Setting F
  D : M.Datum
  realization : Realization D
  Z : GlobalCentralTorus M.G
  ζ : Z.Character
  central : (⟨M.G,Z,ζ⟩ : Σ N : GlobalKGroup F, Σ T : GlobalCentralTorus N, T.Character) =
    ⟨B.G,B.Z,B.ζ⟩
  T : TransferSetup realization ζ
  model : U.AddedModel a m G T A.V (insert (Sum.inr q) A.V)
  outside : Sum.inr q ∉ A.V
  fundamental : model.FundamentalAt (AddedModel.newPlace outside)

namespace ArithmeticRow

variable (J : ArithmeticRow A B q U a m)

/-- Both matrix groups are taken over the Weil group of the Levi. -/
abbrev ambientL := J.G.galoisL.weilPullback J.M.projection.toMonoidHom

structure Inclusion where
  map : J.M.L.group →* J.ambientL.group
  injective : Function.Injective map
  projection : ∀ x, (map x).val.2 = x.val.2

/-- Specialization to a globally trivial cohomology class. Local triviality
alone does not enter as a proof of this condition. -/
def Standard : Prop := Cohomologous J.M.L 1 J.D.datum.cocycle

def standardDatum (h : J.Standard) : StandardEndoscopicDatum J.M.L :=
  { J.D.datum with cohomologous := h }

def placement (ι : J.Inclusion) (h : J.Standard) : LeviPlacement J.ambientL J.M.L where
  inclusion := J.ambientL.group.subtype.comp ι.map
  inj := Subtype.val_injective.comp ι.injective
  lands x := (ι.map x).property
  projection := ι.projection
  datum := J.standardDatum h
  elliptic := J.model.elliptic.2

abbrev places := J.model.Y.addedSet J.model.site

end ArithmeticRow

namespace CoefficientCase.IdentityAuxiliaries.OrbitPositions

variable {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} {L : H.Sources R K}
    (O : H.OrbitPositions R K)

/-- The orders used in forming the two weights of a position. -/
structure GlobalOrders where
  full : A.C.proper.GlobalWeights
  sub : ∀ j, (R.X.atLevi j).C.proper.GlobalWeights
  ambient : ∀ z : O.E.GroupPositions, let P := O.E.pair z.1.1 z.1.2
    full.orders (groupDatum (O.group z)) = ⟨P.kernelRatio,P.centerG,Nat.card P.outer.group⟩
  descent : ∀ (z : O.E.LeviPositions) g, let P := O.E.pair z.1 g
    (sub (O.levi z).1).orders (O.levi z).2 = ⟨P.kernelRatio,P.centerR,Nat.card P.restrict.ker⟩

def basePosition (b : O.E.Class) : R.Position := O.levi ⟨b,(O.E.productBase b).2⟩

namespace Blocks

variable {O} (W : O.Blocks L X)

/-- The arithmetic data at one Levi class. Each product position uses
the same endoscopic class for a fixed transported label. -/
structure ProductIntegrals (q : FinitePlace F) (b : O.E.Class) where
  U : UnramifiedLeviSystem.{0,0,0}
  pair : U.Pair
  datum : U.Datum pair
  J : ArithmeticRow A (R.L.groupAt (O.basePosition b).1) q U pair datum
  level : S = insert (Sum.inr q) A.V
  inclusion : J.Inclusion
  element : W.selection.geometry.I b → J.model.Y.endoClasses J.places
  classes : ∀ l : W.selection.geometry.I b, ∀ i : O.E.Product b,
    J.model.Y.classes J.places ≃ (R.indexRow (W.selection.geometry.product ⟨⟨b,l⟩,i⟩)).classes
  measured : ∀ l i, R.MeasuredAt (element l)
    (W.selection.geometry.product ⟨⟨b,l⟩,i⟩) (classes l i)
  orbital : ∀ l i k, J.model.Y.weighted J.model.top J.places k =
    (R.indexRow (W.selection.geometry.product ⟨⟨b,l⟩,i⟩)).orbital (classes l i k)

namespace ProductIntegrals

variable {W} {b : O.E.Class} (Z : W.ProductIntegrals q b)

abbrev entry (e : Z.U.Ext Z.pair Z.datum) (l : W.selection.geometry.I b) : Z.U.StableEntry :=
  ⟨Z.U.target Z.pair Z.datum e, Z.U.transport Z.pair Z.datum e (Z.J.model.toDatum (Z.element l))⟩

/-- On each flag it suffices to compare ordinary rows at the marked point
and match the stable recursion under the finite action. -/
structure StableFlags (identify : ∀ g : O.E.Over b,
    (O.E.pair b g).extensions.space ≃ Z.U.Ext Z.pair Z.datum) where
  comparison : Z.U.Matching
  transport : ∀ g (x : (O.E.pair b g).extensions.group) l,
    comparison.rel (Z.entry (identify g (O.E.pair b g).extensions.point) l)
      (Z.entry (identify g (x • (O.E.pair b g).extensions.point)) l)
  rows : ∀ g l i, H.FlagRow R K q comparison
    (Z.entry (identify g (O.E.pair b g).extensions.point) l)
    (W.selection.geometry.flag ⟨⟨⟨b,l⟩,g⟩,i⟩)

end ProductIntegrals

/-- Realization using the standard matrix extension list, when the
global coboundary condition holds. -/
structure ProductRow (q : FinitePlace F) (b : O.E.Class) extends W.ProductIntegrals q b where
  standard : J.Standard
  Y : (J.placement inclusion standard).Representatives (O.E.pair b)
  full : ∀ g, A.C.proper.RealizesCentre
    ((Y.action g).datum (O.E.pair b g).extensions.point)
    (groupDatum (O.group ⟨⟨b,g⟩,(O.E.flagBase ⟨b,g⟩).2⟩))
  sub : (R.X.atLevi (O.basePosition b).1).C.proper.RealizesCentre
    (J.standardDatum standard) (O.basePosition b).2
  list : (J.placement inclusion standard).ListData (U.Ext pair datum)
  normalization : ∀ e, U.coeff pair datum e = (iLevi (list.datum e) J.D.datum : ℂ)

namespace ProductRow

variable {W} {b : O.E.Class} (Z : W.ProductRow q b) (V : O.GlobalOrders)
    (P : X.RawFamilies) (ha : A ∈ X.cases) (hs : ∀ i, (R.L.levi i).M ∈ X.cases)
    (hc : ConjugacyMeasureStatement.{0})

def onePlace : W.selection.geometry.OnePlace.{0,0,0,0,0} q b where
  U := Z.U
  pair := Z.pair
  datum := Z.datum
  M := Z.J.model.singletonModel Z.J.outside Z.J.fundamental
  place := Z.J.model.embedding
  v := Z.J.model.point Z.J.outside
  at_q := Z.J.model.at_point Z.J.outside
  single := Z.J.model.singleton Z.J.outside
  element := Z.element
  classes := Z.classes
  factor l i := R.factor_at P ha hs hc (Z.element l) _ (Z.classes l i) (Z.measured l i)
  orbital := Z.orbital
  W := Z.J.M.W
  ambient := Z.J.ambientL
  levi := Z.J.M.L
  B := Z.J.placement Z.inclusion Z.standard
  Y := Z.Y
  indices := extensionIndices b Z.Y O.levi O.group V.full V.sub V.ambient V.descent Z.full Z.sub
  list := Z.list
  normalization := Z.normalization

def stableRows (T : Z.toProductIntegrals.StableFlags (Z.Y.identify Z.list)) :
    (Z.onePlace V P ha hs hc).StableRows :=
  (Z.onePlace V P ha hs hc).ofOrdinaryRows T.comparison
    (fun g x => T.transport g ((Z.Y.action g).project x)) T.rows

end ProductRow
end Blocks
end CoefficientCase.IdentityAuxiliaries.OrbitPositions
end Langlands.Stabilization.Geometric
