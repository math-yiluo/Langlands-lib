import Langlands.Endoscopy.Tempered.ClassicalIncidentChoiceStatement
import Langlands.Endoscopy.Tempered.SplitPowerSlicesStatement

/-! # The incident orbit and its regular coefficient in split types B and C -/

noncomputable section
namespace Langlands.Endoscopy.SplitBC
open Tempered
open scoped Matrix.Norms.Elementwise

universe i o k

/-- For an even-trace fiber with separable representatives, each nilpotent
of maximal index in the normalized list selects one rational orbit. -/
def SplitIncidentChoiceStatement : Prop :=
  ∀ (F : Type) [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CompleteSpace F] [IsUltrametricDist F] [CharZero F] (b : Family) (n : ℕ),
    letI := adjointAction b n F
    MatrixIncidentData.{i,o,k} (points b n F) (lieSpace b n F)
      (fun x => ∀ l : ℕ, x.val ^ l = 0 ↔ size b n ≤ l) (lieTrace b n F)
      (fun w (j : Fin n) => Matrix.trace (w.val ^ (2*j.val + 2))) (2*n^2)

end Langlands.Endoscopy.SplitBC
