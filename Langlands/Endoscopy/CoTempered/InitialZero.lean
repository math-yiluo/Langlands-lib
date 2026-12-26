import Langlands.Endoscopy.CoTempered.StarGeometricProjection
import Langlands.Endoscopy.ECR.UnitaryDerivative

/-! # Two end terms at exponent zero -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR Aubert.General GeneralLinear StarTableQuotient
open StarGeometricProjection
universe t v k i g r o w u

/-- The inducing-rank series with the original residual label on both ends.
The reflected general linear model need only agree up to equivalence. -/
def TableJacquetData.ZeroSeries {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,max g r,o} K}
    {E : Type u} [Field E] [TopologicalSpace E] {W : Type w}
    (D : TableJacquetData B E W) (ρ : W)
    (R : SmoothRep.{0,u,max g r} ℂ (GeneralLinear (D.rank ρ) E)) : Prop :=
  ∀ (H' : B.C.G) (τ : B.S.Irr H'), ∃ H L, D.levi H (D.rank ρ) H' = some L ∧
    Jacquet.Localization.IsLimitOfCompactSubgroups L.U ∧
    (L.induced (D.seg ρ 1) τ).IsAdmissible ∧
    ∃ (M : B.C.G) (m : ℕ) (Z : Fin m → SmoothRep.{0,u,max g r} ℂ (GeneralLinear (D.rank ρ) E))
      (q : Fin m → B.S.Irr M) (b : Fin m → ℕ) (a : ∀ j, Fin (b j) → B.S.Irr H'),
      (∀ j, (Z j).IsIrreducible) ∧ Lower D ρ 1 τ Z q b a ∧
      ListsFactors (jacquet L (L.induced (D.seg ρ 1) τ)).obj (terms D ρ 1 L R τ τ Z b a)

/-- At exponent zero each end contributes one copy of the source. -/
def InitialZeroStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w} (D : TableJacquetData B E W) (ρ : W)
    (R : SmoothRep.{0,u,max g r} ℂ (GeneralLinear (D.rank ρ) E)),
    D.Tower → D.FiniteInduction ρ 1 → (D.seg ρ 1).IsIrreducible → R.IsIrreducible →
    Nonempty (R.representation.Equiv (D.seg ρ 1).representation) → D.ZeroSeries ρ R →
    ∀ (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)) (I : Module.End ℕ (TableIrr B →₀ ℕ)),
      D.Actual jac → D.ActualInduction ρ 1 I → UnitaryDerivative (jac ρ 1) I 2

end Langlands.Endoscopy.CoTempered
