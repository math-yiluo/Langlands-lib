import Langlands.Endoscopy.Classification.LocalSystem
import Langlands.Endoscopy.Classification.LocalPlane

/-! # The packet hypotheses at the standard-degree boundary -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet Index Langlands.Weil.Local

universe u v w i g r o a

namespace LocalSystem
variable {W : Type u} [Group W] [TopologicalSpace W]

/-- On the Deligne plane the principal identity has no sign or index correction. -/
def PlaneCharacter (L : LocalSystem.{u,v,w,i,g,r,o,a} W) : Prop :=
  let x : Key (W := W) none := (oddSO 1).key (plane W false)
  let B := L.table none
  let D := L.transfer none
  ∀ f h, (D.L x).matching (D.L x).principal f h →
    (D.L x).extendedTheta f =
      ∑ j, B.S.theta (B.P x).group ((B.packet x).label j) h.val

/-- Recover the unnormalized sum on each permitted component of the
full orthogonal plane, for arbitrary parameters. -/
def OrthogonalPlane (L : LocalSystem.{u,v,w,i,g,r,o,a} W) : Prop :=
  let B := L.table none
  let D := L.transfer none
  ∀ ψ : (splitEven 1 : Index (Quadratic W)).Param,
    let x : Key (W := W) none := (splitEven 1).key ψ
    ∀ (s : A (B.P x).I) f, B.S.Support (B.P x) s f →
      let E := D.E x (s + (B.P x).sArthur)
      ∀ h, E.Matches f h → 2 * E.value h =
        ∑ j, B.sign x j s * B.S.theta (B.P x).group ((B.packet x).label j) f

/-- Local conclusions at one degree before the co-tempered step. -/
def Boundary (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (C : Comparisons W)
    (G : Index (Quadratic W)) : Prop :=
  let A := L.claims C
  (A.Hypothesis1104 G ↔ L.PacketInput G) ∧
  (A.Hypothesis511 G ↔ L.TemperedInput G) ∧
  (A.Below G → L.Early C G →
    A.Hypothesis1104 G ∧ A.LeviPackets G ∧ A.Hypothesis511 G ∧
    L.PacketInput G ∧ L.TemperedInput G)

/-- The two ranges on the split orthogonal tower, and the application of
all nine steps to the swapped parameter on SO₃. -/
def PlaneCases (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (C : Comparisons W) : Prop :=
  let A := L.claims C
  (A.Below (splitEven 1) → L.Early C (splitEven 1) →
    L.Character (oddSO 1) (plane W false) ∧
      (L.table none).TemperedSubset ((oddSO 1).key (plane W false)) ∧ L.PlaneCharacter) ∧
  (A.Below (splitEven 2) → L.Early C (splitEven 2) →
    (∀ ψ, L.Relations splitFourLevi.residual ψ) ∧
    L.OrthogonalPlane ∧ L.Relations (oddSO 1) (plane W true)) ∧
  (A.Steps → (L.ops none).Scalar ((oddSO 1).key (plane W true)) ∧
    (L.ops none).ALIR ((oddSO 1).key (plane W true)))

end LocalSystem

/-- Specialization of the packet inputs and its nonarchimedean applications. -/
def LocalBoundaryStatement : Prop :=
  (∀ (W : Type u) [Group W] [TopologicalSpace W]
    (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (C : Comparisons W) G, L.Boundary C G) ∧
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p),
    let W := localWeilGroup F
    (oddSO 1).Tempered (plane W false) ∧ (oddSO 1).CoTempered (plane W true) ∧
    ¬ (oddSO 1).Tempered (plane W true) ∧
    ∀ (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (C : Comparisons W), L.PlaneCases C

end Langlands.Endoscopy.Classification
