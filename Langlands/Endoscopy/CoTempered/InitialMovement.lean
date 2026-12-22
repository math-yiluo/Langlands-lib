import Langlands.Endoscopy.CoTempered.InitialSupported
import Langlands.Endoscopy.CoTempered.InitialRationalExchange
import Langlands.Endoscopy.CoTempered.InitialComponentExchange
import Langlands.Endoscopy.CoTempered.JacquetHead

/-! # Movement in an isolated column of the tempered table -/

noncomputable section
set_option maxHeartbeats 1200000
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR Finsupp
open SmoothRep SmoothRep.FiniteLengthGrothendieckGroup Aubert.General Aubert.Twisted
open scoped Classical CategoryTheory.MonObj

universe u j g r t v k i o w a

/-- The action on a nonempty isolated induction moves at least one term. -/
def InitialMovement {W U : Type*} (S : DerivativeSystem W) (j : S.Rep ↪ U)
    (a : Equiv.Perm U) (b : W) (I : Module.End ℕ (U →₀ ℕ)) : Prop :=
  ∀ t, InitialDiscrete S t → (∀ d, (b,d) ∉ S.param t) → I (single (j t) 1) ≠ 0 →
    ∃ u, I (single (j t) 1) u ≠ 0 ∧ a u ≠ u

namespace InitialColumn
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}

/-- Sum the constituent classes at a given group, with their multiplicities. -/
def classes {B : PacketTable.{t,v,k,i,g,r,o} K} (H : B.C.G)
    {A : Type a} [AddCommMonoid A] (cls : B.S.Irr H → A) : (TableIrr B →₀ ℕ) →ₗ[ℕ] A :=
  linearCombination ℕ fun x : TableIrr B =>
    if h : x.1 = H then cls (Eq.rec (motive := fun y _ => B.S.Irr y) x.2 h) else 0

/-- Class of the actual packet model. -/
def packetClass (L : LocalGroup.{g}) (π : L.Irr.{g,r}) :=
  ofRepresentation (L.model π) (hasFiniteLength_of_isIrreducible π.val.exists_eq.choose_spec.choose)

/-- The term in degree one is compared with the entire column, before
identifying the other constituent. -/
structure Signed (J : Type j) (L : LocalGroup.{g}) (D : IndexTwo L.identity.toSubgroup)
    (M : L.AubertModels.{g,max j g r}) (π : L.Irr.{g,max j g r})
    (x : FiniteLengthGrothendieckGroup.{0,g,max j g r} ℂ L.X) where
  [lc : LocallyCompactSpace L.identity.toSubgroup]
  [na : NonarchimedeanGroup L.identity.toSubgroup]
  [finite : Fintype J]
  [order : LinearOrder J]
  C : IndexTwo.TerminalData D J
  len₀ : (InitialComponent.term.{j,g,r} C π 0).HasFiniteLength
  len₁ : (InitialComponent.term.{j,g,r} C π 1).HasFiniteLength
  zero : ofRepresentation (InitialComponent.term.{j,g,r} C π 0) len₀ = packetClass L π
  one : ofRepresentation (InitialComponent.term.{j,g,r} C π 1) len₁ = x
  injective : Function.Injective (InitialComponent.first.{j,g,r} C π)
  terminal : Nonempty ((C.fullObj.{j,g,max j r} 1 (L.model π)).representation.Equiv
    (M.sharp π).representation)

/-- The connected computation takes place on a rational point group. -/
def Cuspidal {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (D : LocalGroup.RationalChart F) {L : LocalGroup.{g}}
    (e : D.X ≃ₜ* L.X) (x : FiniteLengthGrothendieckGroup.{0,u,max (u+1) r} ℂ D.X) : Prop :=
  ∃ J : Finset D.Roots, IsMaximalStandard J ∧
    let C := D.system.{u,r} (D.pointMeasure e)
    ∃ (σ : SmoothRep.{0,u,max (u+1) r} ℂ (C.M J)) (hi : σ.IsIrreducible),
      IsLeviCuspidal C.P C.M C.U C.closed J (C.hM J) (C.hL J) σ ∧
      ofRepresentation ((normalizedInductionFunctor (C.h J) (C.closed J)).obj σ)
        ((C.finite J).1 σ (hasFiniteLength_of_isIrreducible hi)) = x

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {B : PacketTable.{t,v,k,i,g,max (u+1) j g r,o} K}

/-- Induction is supported at one group. There its exact class is calculated
by maximal cuspidal induction or by the signed complex, with a separate
alternative for the plane. -/
def Realized (J : B.C.G → Type j) (O : B.Operators.{t,v,k,i,g,max j g r,o,u} F) (x : TableIrr B →₀ ℕ) : Prop :=
  ∃ H : B.C.G, (∀ q, x q ≠ 0 → q.1 = H) ∧
    (∀ h : B.C.kind H ≠ .evenO,
      Cuspidal.{u,g,max j g r} (O.chart H h) (O.equiv H h)
        (classes H ((O.chart H h).pointClass (O.equiv H h)) x)) ∧
    (∀ h : B.C.kind H = .evenO, ∃ (D : IndexTwo (B.Y.group H).identity.toSubgroup) (π : B.S.Irr H),
      x ⟨H,π⟩ ≠ 0 ∧ (Nonempty (Signed.{j,g,max (u+1) r} (J H) (B.Y.group H) D (O.full H h) π
        (classes H (packetClass (B.Y.group H)) x)) ∨
        ∃ τ, InitialComponent.Plane (B.Y.group H) (O.full H h) π τ))

end InitialColumn

/-- Assembly of the connected and component calculations on the same table
and with the same duality that assigns the packets. -/
def InitialMovementStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {B : PacketTable.{t,v,k,i,g,max (u+1) j g r,o} K} {W : Type w} [DecidableEq W]
    (J : B.C.G → Type j) (O : B.Operators.{t,v,k,i,g,max j g r,o,u} F) (T : JacquetTable B W)
    (U : Equiv.Perm (TableIrr B)) (b : W) (I : Module.End ℕ (TableIrr B →₀ ℕ)),
    JacquetHead.Action (B.duality O.models) U →
    InitialSupported T.system T.spectrum.code b (T.jac b 1) I →
    (∀ t : TableOcc B, InitialDiscrete T.system t → (∀ d, (b,d) ∉ t.param T.L) →
      I (single t.code 1) ≠ 0 → InitialColumn.Realized.{u,j,g,r,t,v,k,i,o} J O (I (single t.code 1))) →
    InitialMovement T.system T.spectrum.code U.symm b I

end Langlands.Endoscopy.CoTempered
