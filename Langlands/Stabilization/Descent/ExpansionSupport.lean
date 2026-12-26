import Langlands.Stabilization.Descent.ParameterDescent
import Langlands.Stabilization.Descent.ParameterSupport
import Langlands.Stabilization.Descent.LevelComparison
import Langlands.Stabilization.Descent.TransferSupport

/-! # The level and image cases of MW VII.3.7 -/

noncomputable section

open Filter

namespace Langlands.Stabilization.Descent.GeometricCoefficients.System.Parameters

open Global StableCorrespondence Endoscopy.Weighted.OrbitalGerm

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {S : System.{u} F V} (P : S.Parameters) (R : P.Places) (D : P.Centralizers)

/-- At each endoscopic occurrence in the auxiliary expansion the unipotent
functional lives at the identity. Insertion in descent tends to the class at `V`. -/
def DescentGerms : Prop :=
  ∀ i (j : (S.family i).J), ∃ G : ((S.family i).term j).Germs, ∀ Q y,
    y ∈ (P.data (S.child i j).val).fibre Q →
    (D (S.child i j) y).model.Elliptic → (R (S.child i j).val).GoodLevel y →
    let d := D (S.child i j) y
    d.stableUnipotent ∈ geometricAt d.group.stable d.rows.near ∧
    Tendsto d.rows.insert d.rows.near (G.near Q)

/-- A nonzero principal contribution or a nonzero individual transfer
with its two local classes and an elliptic endoscopic parameter. -/
def Contributor (i : S.I) (x : (P.data i).Param) : Prop :=
  (∃ h : (S.input i).X.QuasiSplitInner,
    (D ⟨i, h⟩ x).model.Elliptic ∧ P.descended R D ⟨i, h⟩ x ≠ 0) ∨
  ∃ j y Q O, (P.norm i j).onStab y = x ∧ (D (S.child i j) y).model.Elliptic ∧
    (R (S.child i j).val).GoodLevel y ∧
    ((S.family i).term j).weightedMap (P.descended R D (S.child i j) y) ≠ 0 ∧
    y ∈ (P.data (S.child i j).val).fibre Q ∧ Q ∈ endoscopicClasses ((S.family i).term j).charts O ∧
    x ∈ (P.data i).fibre O

/-- VII.3.7 (1),(3) on the two sides of VII.3.3, including the witness
of an elliptic parameter on the transfer side. -/
def ExpansionSupportStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (S : System.{u} F V)
    (P : S.Parameters) (R : P.Places) (D : P.Centralizers),
    P.LocalDiagrams → P.OutsideChanges R → P.DescentGerms R D →
    ∀ i x, (R i).Good x →
      (P.expansion R D i x ≠ 0 → (R i).GoodLevel x ∧ (R i).Realized x ∧ P.Contributor R D i x) ∧
      ((P.data i).RationalSupport → (P.data i).RationalLocalization → (R i).RationalPlaces →
        (¬ (R i).GoodLevel x ∨ ¬ (R i).Realized x) →
        (P.data i).invariant x = 0 ∧ P.expansion R D i x = 0)

end Langlands.Stabilization.Descent.GeometricCoefficients.System.Parameters
