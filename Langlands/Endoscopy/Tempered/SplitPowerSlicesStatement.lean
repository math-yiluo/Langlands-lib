import Langlands.Endoscopy.Tempered.MatrixPowerSlicesStatement
import Langlands.Endoscopy.Tempered.SplitOrbitScalingStatement

/-! # Odd-power centralizer frames and regular slices in split types B and C -/

noncomputable section
namespace Langlands.Endoscopy.SplitBC
open Tempered
open scoped Matrix.Norms.Elementwise

universe i o k

/-- The odd power frame gives regular slices for the even trace invariants
at every nilpotent of maximal index in split symplectic and odd orthogonal type. -/
def SplitPowerSlicesStatement : Prop :=
  ∀ (F : Type) [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CompleteSpace F] [IsUltrametricDist F] [CharZero F] (b : Family) (n : ℕ),
    letI := adjointAction b n F
    PowerSliceData.{i,o,k} (points b n F) (lieSpace b n F)
      (fun x => ∀ l : ℕ, x.val ^ l = 0 ↔ size b n ≤ l) (LinearMap.id (R := F))
      (fun _ : Fin n => (1 : F)) (fun j => 2*j.val + 1) (2*n^2)

end Langlands.Endoscopy.SplitBC
