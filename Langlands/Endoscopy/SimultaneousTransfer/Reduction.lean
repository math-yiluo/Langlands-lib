import Langlands.Endoscopy.SimultaneousTransfer.Elliptic
import Langlands.Endoscopy.SimultaneousTransfer.Filtration

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer

universe u v w z

/-- Assemble MW I.4.11(i) from individual matching, proper Levi comparison,
the graded pieces, elliptic inversion and the local cuspidal equations. -/
def NonarchimedeanReductionStatement : Prop :=
  ∀ (D : Diagram.{u,v,w}) (m : D.Rows) (L : Layers D),
    D.Covered → (∀ e, (m e).ExistsMatches) → (∀ e, (m e).Determines) →
    (∀ T, D.Transfers m T → ∃ U, L.Comparison T U) →
    L.SourceGrading → L.TargetLeading → L.ProperDetection → L.ProperLifting →
    D.EllipticInversion m → ∀ {Ω : Type z} [TopologicalSpace Ω]
      (π : D.Regular m → Option Ω), D.LocalComparison m π → NonarchimedeanStatement D m

end Langlands.Endoscopy.SimultaneousTransfer
