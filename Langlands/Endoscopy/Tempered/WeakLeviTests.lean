import Langlands.Endoscopy.Tempered.WeakPacket
import Langlands.Endoscopy.Tempered.InducedWeakStatement
import Langlands.Endoscopy.Packet.CoTempered

/-! # Levi tests from the combined character of the auxiliary packets -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered.WeakGlobalization

universe i s v l j x y f h r u k a z

namespace Signs
variable {I : Type i} [Fintype I] {B : Signs I} {M : B.Presentation.{i,s}}
    {X : Type x} {V : Type v} [Fintype V]

/-- Evaluation at the difference from a base point on the component fibre. -/
def coord (e : X ↪ M.S) (b : X) : Multiplicative (Module.Dual Bit M.S) →* ℂ where
  toFun ξ := Packet.parityCharacter (ξ.toAdd (e b))
  map_one' := Packet.parityCharacter.map_zero_eq_one
  map_mul' ξ η := Packet.parityCharacter.map_add_eq_mul (ξ.toAdd (e b)) (η.toAdd (e b))

/-- Traces grouped by the Levi packet member, with the nonzero coefficient
at the chosen origin kept separate. -/
structure TraceData (P : V → RealPacket.{i,s,l,j} M) where
  Y : V → Type y
  trace : ∀ v, (P v).members → Y v → ℂ
  scalar : ∀ v, (P v).members → ℂ
  nonzero : ∀ v m, scalar v m ≠ 0

namespace TraceData
variable {P : V → RealPacket.{i,s,l,j} M} (T : TraceData.{i,s,v,l,j,y} P)

def tests (e : X ↪ M.S) : LeviTests.{x,v,y,j} X where
  V := V
  Y := T.Y
  I v := (P v).members
  trace := T.trace
  label v m b := T.scalar v m * Packet.parityCharacter ((P v).pull m (e b))

/-- Local expansion before multiplication over the real places. -/
def Expands (e : X ↪ M.S) (A : ∀ v, X → T.Y v → ℂ) : Prop :=
  ∀ v b t, A v b t = ∑ m, T.scalar v m *
    Packet.parityCharacter ((P v).label m ((P v).restrict (e b))) * T.trace v m t

end TraceData
end Signs

/-- Realization on the same admissible global test for all components. -/
def LeviFactors {X : Type x} {F : Type f} (D : RestrictedComparison X F) (L : LeviTests X) : Prop :=
  ∀ (p : F) (q : ∀ b, (D.distinguished b).target),
    (∀ b, (D.distinguished b).matchesTest p (q b)) →
    ∀ (g : ∀ w, D.tests w) (k' : ∀ w b, (D.auxiliary w b).target),
    (∀ w b, (D.auxiliary w b).matchesTest (g w) (k' w b)) →
    ∀ t : ∀ v, L.Y v, ∃ z : D.Z, ∀ b,
      D.operatorTerm b z = (D.distinguished b).op p *
        (∏ w, (D.auxiliary w b).op (g w)) * L.value b t ∧
      D.endoscopicTerm b z = (D.distinguished b).stable (q b) *
        (∏ w, (D.auxiliary w b).stable (k' w b)) * L.value b t

/-- The auxiliary packet characters give the hypotheses for isolation on
any component set embedded in the Levi group by a choice of origin. -/
def WeakLeviTestsStatement : Prop :=
  ∀ {I : Type i} [Fintype I] {B : Signs I} {M : B.Presentation.{i,s}}
    {V : Type v} [Fintype V] (P : V → Signs.RealPacket.{i,s,l,j} M),
    Signs.Covers P → ∀ {X : Type x} (e : X ↪ M.S) (T : Signs.TraceData.{i,s,v,l,j,y} P),
      Function.Injective (Signs.coord (M := M) e) ∧
      (T.tests e).Covers (Signs.coord (M := M) e) ∧
      ∀ {F : Type f} (D : RestrictedComparison.{x,f,h,r,u,k,a,z} X F)
        (A : ∀ v, X → T.Y v → ℂ), T.Expands e A →
        (∀ t : ∀ v, T.Y v, ∃ t' : D.archTests, ∀ b, D.arch b t' = ∏ v, A v b (t v)) →
        D.RealizesLevi (T.tests e) ∧ (D.Factors → LeviFactors D (T.tests e))

end Langlands.Endoscopy.Tempered.WeakGlobalization
