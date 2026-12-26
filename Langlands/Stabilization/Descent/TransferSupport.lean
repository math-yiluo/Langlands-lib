import Langlands.Stabilization.Descent.ParameterLocalization

/-! # Local correspondence detected by nonzero transfer -/

noncomputable section

open Filter

namespace Langlands.Stabilization.Descent.GeometricCoefficients

open Global StableCorrespondence Endoscopy.Weighted.OrbitalGerm

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

namespace Term

variable {A B : Input F V} {D : A.X.Datum} (e : Term A B D)

/-- Regular matching rows near each stable class of the endoscopic space.
At classes with no correspondent the nearby regular rows have empty support. -/
structure Germs where
  near : B.Class → Filter B.stable.Index
  nonempty : ∀ Q, (near Q).NeBot
  detects : ∀ Q, Detects B.stable (near Q) e.rows.regular
  empty : ∀ Q, (¬ ∃ O, Q ∈ endoscopicClasses e.charts O) →
    ∀ᶠ k in near Q, ∀ h : k ∈ e.rows.regular, (e.rows.coeff ⟨k, h⟩).support = ∅

/-- Support of the functional used in transfer, on the stable quotient. -/
def Germs.SupportedAt {e : Term A B D} (G : e.Germs) (Q : B.Class) (d : Dist B.ordinary) : Prop :=
  B.lift.val.dualMap d ∈ geometricAt B.stable (G.near Q)

end Term

namespace System.Parameters

variable {S : System.{u} F V} (P : S.Parameters)

/-- Surjectivity in the inner case and compatibility of the two maps in
VII.1.8, with finiteness of the local parameter fibres. -/
def LocalDiagrams : Prop :=
  (∀ i : S.Inner, Function.Surjective (P.data i.val).chiV) ∧
  ∀ i (j : (S.family i).J),
    (∀ y, (P.data i).loc ((P.norm i j).onStab y) =
      P.normV i j ((P.data (S.child i j).val).loc y)) ∧
    (∀ O, (P.localFibre i j O).Finite) ∧
    ∀ O, endoscopicClasses ((S.family i).term j).charts O ⊆ P.localFibre i j O

/-- The support step of VII.1.12 and VII.3.7 for both class and parameter
coefficients, keeping a nonzero transfer before collecting classes. -/
def TransferSupportStatement : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (A B : Input F V)
    (D : A.X.Datum) (e : Term A B D) (G : e.Germs) (Q : B.Class) (d : Dist B.ordinary),
    G.SupportedAt Q d → e.weightedMap d ≠ 0 → ∃ O, Q ∈ endoscopicClasses e.charts O) ∧
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (S : System.{u} F V)
    (P : S.Parameters), P.LocalDiagrams →
    ((∀ i (j : (S.family i).J), ∃ G : ((S.family i).term j).Germs,
        ∀ Q, G.SupportedAt Q (S.SA (S.child i j) Q)) → P.EndoscopicLocalization) ∧
    ∀ i (j : (S.family i).J) (G : ((S.family i).term j).Germs) (d : P.Values (S.child i j).val),
      (∀ Q y, y ∈ (P.data (S.child i j).val).fibre Q → G.SupportedAt Q (d y)) →
      ∀ x, P.term i j d x ≠ 0 → ∃ y Q O,
        (P.norm i j).onStab y = x ∧ ((S.family i).term j).weightedMap (d y) ≠ 0 ∧
        y ∈ (P.data (S.child i j).val).fibre Q ∧ Q ∈ endoscopicClasses ((S.family i).term j).charts O ∧
        x ∈ (P.data i).fibre O

end System.Parameters

end Langlands.Stabilization.Descent.GeometricCoefficients
