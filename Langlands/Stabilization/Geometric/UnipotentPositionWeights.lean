import Langlands.Stabilization.Geometric.UnipotentOrbitPositions
import Langlands.Stabilization.Geometric.RealizedTransfers

/-! The two position weights from the global data of the transfer representatives. -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Coefficient

variable {F : Type} [Field F] [NumberField F]

/-- The three numerical invariants in the ordinary global coefficient. -/
structure TransferOrders where
  kernel : ℚ
  center : ℕ
  outer : ℕ

namespace TransferOrders

def weight (x : TransferOrders) : ℂ := (x.kernel : ℂ) / x.center / x.outer

def principal : TransferOrders := ⟨1,1,1⟩

theorem weight_principal : principal.weight = 1 := by simp [weight,principal]

variable {W : Type} [Group W] [TopologicalSpace W] {L : MatrixLGroup W}
    {a : W → ComplexGL L.n} {D : EndoscopicDatum L.untwisted a}

def ofData (B : GlobalData F D) : TransferOrders := ⟨k B,barredCentreOrder D,Nat.card D.Out⟩

/-- In the ordinary group the centralizer of the twist imposes no
restriction on the connected fixed centre. -/
theorem ordinary (B : GlobalData F D) : (arthurCoefficient B : ℂ) = (ofData B).weight := by
  have he : kappaG L.untwisted = neutral (fixedG L.untwisted) := by
    refine inf_eq_left.mpr fun x _ => ?_
    rw [Subgroup.mem_centralizer_iff]
    rintro y (rfl : y = L.untwisted.twist)
    exact (one_mul x).trans (mul_one x).symm
  have hκ : componentOrder (kappaG L.untwisted) = 1 := by
    rw [he,componentOrder,Subgroup.index_eq_one]
    let Z := fixedG L.untwisted
    have hc : ConnectedSpace (neutral Z) := by
      apply isConnected_iff_connectedSpace.mp
      have hz : (neutral Z : Set (ComplexGL L.untwisted.n)) = connectedComponentIn (Z : Set _) 1 := by
        rw [connectedComponentIn_eq_image (show (1 : ComplexGL L.untwisted.n) ∈ (Z : Set _) from Z.one_mem)]
        rfl
      rw [hz]
      exact isConnected_connectedComponentIn_iff.mpr Z.one_mem
    change Subgroup.connectedComponentOfOne (neutral Z) = ⊤
    refine eq_top_iff.mpr fun x _ => ?_
    change x ∈ connectedComponent (1 : neutral Z)
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  simp [arthurCoefficient,hκ,weight,ofData,div_eq_mul_inv]

end TransferOrders

namespace ProperTransfers

attribute [local instance] EllipticRepresentatives.group EllipticRepresentatives.topology
  EllipticRepresentatives.localGroup EllipticRepresentatives.localTopology

variable {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T} (P : ProperTransfers.{0,0,0,0} D)

/-- Coefficient data on the actual representative list. -/
structure GlobalWeights where
  data : ∀ e, GlobalData F (P.reps.datum e).datum
  weight : ∀ e, (P.aux e).weight = arthurCoefficient (data e)

variable {P} (U : P.GlobalWeights)

def GlobalWeights.orders : Option P.reps.Index → TransferOrders
  | none => TransferOrders.principal
  | some e => TransferOrders.ofData (U.data e)

theorem GlobalWeights.value (e : Option P.reps.Index) :
    (e.elim 1 fun i => ((P.aux i).weight : ℂ)) = (U.orders e).weight := by
  cases e with
  | none => exact TransferOrders.weight_principal.symm
  | some i =>
    change ((P.aux i).weight : ℂ) = _
    rw [U.weight]
    exact TransferOrders.ordinary (U.data i)

end ProperTransfers

/-- Use the realization and its own centre coordinates for each proper datum. -/
def RealizedTransfers.globalWeights {S : Setting F} {Z : GlobalCentralTorus S.G}
    {ζ : Z.Character} {V : Finset (Place F)} {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    (P : RealizedTransfers (S := S) D) : P.proper.GlobalWeights where
  data e := (P.entry e).rep.realization.globalData (P.entry e).rep.property.2
    (P.entry e).rep.centreG (P.entry e).rep.centreH
  weight _ := rfl

namespace CoefficientCase.IdentityAuxiliaries

variable [DecidableEq (Place F)] {A : CoefficientCase.{0,0,0,0} F} {S : Finset (Place F)}
    {p : A.ζ.Part A.V} {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S}

def groupDatum : H.FlagPosition R K → Option A.C.proper.reps.Index
  | .inl ⟨e,_⟩ => some e
  | .inr _ => none

theorem flagWeight_orders (U : A.C.proper.GlobalWeights) (z : H.FlagPosition R K) :
    (H.flagWeightAt R K z : ℂ) = (U.orders (groupDatum z)).weight := by
  rcases z with ⟨e,_⟩ | _
  · exact U.value (some e)
  · simp [flagWeightAt,groupDatum,ProperTransfers.GlobalWeights.orders,TransferOrders.weight_principal]

/-- Use the kernel ratios and centre and outer orders for the actual
transfer lists at the original group and at the enlarged Levis. -/
def OrbitPositions.ofWeights (E : LeviOrbitFamily.{0,0})
    (levi : E.LeviPositions ↪ R.Position) (group : E.GroupPositions ↪ H.FlagPosition R K)
    (U : A.C.proper.GlobalWeights) (V : ∀ M, (R.X.atLevi M).C.proper.GlobalWeights)
    (original : ∀ z, R.ordersAt (levi z).1 = (E.inner z.1).orders)
    (prime : ∀ z, H.flagOrdersAt R K (group z) = (E.pair z.1.1 z.1.2).prime.orders)
    (ambient : ∀ z : E.GroupPositions, let P := E.pair z.1.1 z.1.2
      U.orders (groupDatum (group z)) = ⟨P.kernelRatio,P.centerG,Nat.card P.outer.group⟩)
    (descent : ∀ (z : E.LeviPositions) g, let P := E.pair z.1 g
      (V (levi z).1).orders (levi z).2 = ⟨P.kernelRatio,P.centerR,Nat.card P.restrict.ker⟩) :
    H.OrbitPositions R K where
  E := E
  levi := levi
  group := group
  original := original
  prime := prime
  leviWeight z g := ((V (levi z).1).value (levi z).2).trans (congrArg TransferOrders.weight (descent z g))
  groupWeight z := (flagWeight_orders U (group z)).trans (congrArg TransferOrders.weight (ambient z))

end CoefficientCase.IdentityAuxiliaries
end Langlands.Stabilization.Geometric
