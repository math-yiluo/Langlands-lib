import Langlands.Endoscopy.Generic.BifactorDescent

/-! # Leading terms on a contracting family of absolute factors -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open SimultaneousTransfer Tempered.DirectProduct Filter
open scoped _root_.Topology
universe u v

/-- Fixed root data along a square ray, with varying parameters in the two
pairing charts tending to their respective marked points. -/
structure FactorRay (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] where
  Orbit : Type u
  [finite : Fintype Orbit]
  chart : Orbit → RootChart F
  continuous : ∀ j, Continuous (algebraMap F (chart j).K)
  typeTwo : Orbit → Bool
  dualNorm : Orbit → ℂˣ
  y : ∀ j, (chart j).K
  a : ∀ j, (chart j).Kˣ
  I : PairingChart.{u,v} F
  J : PairingChart.{u,v} F
  left : F → I.T
  right : F → J.T
  left_limit : Tendsto left (𝓝 0) (𝓝 I.a)
  right_limit : Tendsto right (𝓝 0) (𝓝 J.a)

attribute [instance] FactorRay.finite

namespace FactorRay
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (Q : FactorRay.{u,v} F)

/-- Coordinates on a root product after identifying its orbits. -/
def pull (R : RootProduct F) (e : R.Orbit ≃ Q.Orbit) : RootCoordinates R where
  chart j := Q.chart (e j)
  y j := Q.y (e j)
  a j := Q.a (e j)

/-- Equality of root inputs up to the indicated field embeddings, and
compatibility of the pairing cycles up to boundaries. No smallness test. -/
def Presents (P : Pieces F) (t : Fˣ) : Prop :=
  (∃ e : P.roots.Orbit ≃ Q.Orbit,
    (∀ j, (P.roots.term j).typeTwo = Q.typeTwo (e j) ∧
      (P.roots.term j).dualNorm = Q.dualNorm (e j)) ∧
    (Q.pull P.roots e).Displays (fun _ => Set.univ) t) ∧
  Bifactor.PairingRestriction (Q.I.q (Q.left t.val)) P.splitting ∧
  Bifactor.PairingRestriction (Q.J.q (Q.right t.val)) P.inv

def argument (j : Q.Orbit) : (Q.chart j).K :=
  rootLinearArgument (Q.typeTwo j) (Q.dualNorm j) (Q.chart j).z (Q.a j) (Q.y j)

def Regular : Prop := ∀ j, Q.argument j ≠ 0

/-- The leading root product times the two inverse pairings. -/
def leading (h : Q.Regular) : ℂˣ :=
  (∏ j, (Q.chart j).χ (Units.mk0 _ (h j))) * Q.I.value * Q.J.value

def Unitary : Prop := (∀ j, ProperSpace (Q.chart j).K) ∧ Q.I.Liftable ∧ Q.J.Liftable

end FactorRay

/-- Smallness is uniform in the actual pieces presented by a fixed ray,
including the identifications of the root orbits. -/
def FactorRayStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (Q : FactorRay.{u,v} F)
    (t : ℕ → Fˣ), Tendsto (fun l => (t l : F)) atTop (𝓝 0) →
    ∀ (U : ∀ C : RootChart F, Set C.K) (V : ∀ C : PairingChart.{u,v} F, Set C.T),
      (∀ C, U C ∈ 𝓝 0) → (∀ C, V C ∈ 𝓝 C.a) →
      ∀ᶠ l in atTop, ∀ P : Pieces F, Q.Presents P (t l) →
        ∃ (h : Q.Regular) (M : RootCoordinates P.roots) (hM : M.Regular),
          M.Displays U (t l) ∧ Q.I.Displays V P.splitting ∧ Q.J.Displays V P.inv ∧
          M.product hM * Q.I.value * Q.J.value = Q.leading h ∧
          (∀ (ε : Epsilon F) (ω : WhittakerData F),
            P.reduced ε ω = ε.value ω.character * Q.leading h) ∧
          (Q.Unitary → ‖(Q.leading h : ℂ)‖ = 1)

end Langlands.Endoscopy.Generic
