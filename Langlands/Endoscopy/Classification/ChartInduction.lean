import Langlands.Endoscopy.Classification.ResidualCharts
import Langlands.Endoscopy.Classification.ResidualForms
import Langlands.Endoscopy.Classification.TensorRange

/-! # One-pair induction from tensor catalogues and parabolic coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Correspondence Langlands.Weil.Local Parameter LocalKind CoTempered
open MeasureTheory MeasureTheory.Measure SimultaneousTransfer
universe u v w i h o a l
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,u,max u h,o,a} (localWeilGroup F))

/-- The same tensor catalogue supplies the general linear strings and
realizes removal of a dual pair in smaller rank. -/
def InductionCatalog (K : Option (Quadratic (localWeilGroup F))) : Prop :=
  let B := L.table K
  Nonempty (PacketCoordinates B) ∧ B.OrdinaryDeterminants ∧
    ∃ (E : PadicField.{u} p) (ρ : ∀ b, ARep nonarchimedean (localWeilGroup E) (B.C.dim b))
      (M : B.TensorCatalog ρ) (e : ReciprocityCandidate E) (c : SupercuspidalMap.{u,0,max u h} E),
      (∀ G he, Continuous (M.weil G he).symm) ∧
      SupercuspidalDeterminantCompatibility E e c ∧ (L.ops K).linear.FromRows E c M.weilRow

end LocalSystem

namespace PacketTable.Transfers.Operators
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,u,max u h,o} K} {D : B.Transfers.{u,v,w,i,u,max u h,o,a}}
    (R : D.Operators)

/-- For a self-dual block use the chosen intertwining model. For other
blocks use a chart with finite length, linked tests and determinant support. -/
structure OnePairCharts (x : Key K) : Prop where
  endpoint : B.TrivialEndpoint
  second : SecondCountableTopology (B.group x).X
  unimodular : ∀ z : (B.group x).X, modularCharacter z = 1
  marked : ∀ q : B.Presentation x, q.t = 1 →
    (∀ j (z : (R.linear.group (B.C.dim (q.gl j))).X), modularCharacter z = 1) ∧
    (∀ z : (B.group q.residual).X, modularCharacter z = 1) ∧
    ∀ [NonarchimedeanGroup (B.group x).X], ∃ dy : Measure (R.linear.Levi q),
      Nonempty ((R.model q).Coordinates dy)
  unmarked : ∀ q : B.ProperInduction x, q.t = 1 → ¬ (∀ j, B.C.dualConj (q.gl j) = q.gl j) →
    (∀ j (z : (R.linear.group (B.C.dim (q.gl j))).X), modularCharacter z = 1) ∧
    (∀ z : (B.group q.residual).X, modularCharacter z = 1) ∧
    SecondCountableTopology (B.group q.residual).X ∧
    ∃ _sg : ∀ j, SecondCountableTopology (R.linear.group (B.C.dim (q.gl j))).X,
      ∀ [NonarchimedeanGroup (B.group x).X],
        letI := second
        Nonempty (q.ResidualChart.{u,v,w,i,u,h,o,a,l} R)

end PacketTable.Transfers.Operators

/-- Catalogue consequences, the trace and splitting on a proper row, and
positivity after the current local relations. -/
def ChartInductionStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p),
    let W := localWeilGroup F
    ∀ (L : LocalSystem.{u,v,w,i,u,max u h,o,a} W) (C : Comparisons W)
      (G : Index (Quadratic W)), L.InductionCatalog F G.extension →
      let B := L.table G.extension
      let R := L.ops G.extension
      let A := L.componentClaims C
      L.TowerStrings F G.extension ∧ StandardRange B ∧ (∀ y, B.PairRemoval y) ∧
      (ParabolicChart.OrdinaryInductionTraceStatement.{u,max u h} → A.Below G → ∀ ψ,
        let x := G.key ψ
        R.OnePairCharts.{u,v,w,i,h,o,a,l} x →
          R.ResidualInductionFormula.{u,v,w,i,h,o,a,l} x ∧
          (∀ q : B.Presentation x, q.t = 1 → (R.model q).Normalized (B.group x)) ∧
          R.ResidualInput.{u,v,w,i,u,max u h,o,a,l} x ∧
          (A.AllParameters G → ¬ G.Tempered ψ → ¬ B.DistinctGood x →
            B.PositiveInduction R.linear x ∧ B.UnitaryMembers x))

end Langlands.Endoscopy.Classification
