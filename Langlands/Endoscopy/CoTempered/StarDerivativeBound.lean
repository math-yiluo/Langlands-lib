import Langlands.Endoscopy.ECR.StableSubspace

/-! # Bounding highest derivatives of a multiplicity-free packet -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet ECR ECR.DerivativeRank Finsupp
open scoped Classical
universe u i b o

/-- Vanishing of the next divided power on the stable packet implies
memberwise vanishing. At each ambient label the whole packet contributes
at most one after division of the highest power by the factorial. -/
def StarDerivativeBoundStatement : Prop :=
  ∀ {U : Type u} {I : Type i} {B : Type b} [AddCommGroup B]
    (L : PairedPacket.{i,b,o} I B) (s : I ↪ U) (F G : Module.End ℕ (U →₀ ℕ)) (k : ℕ),
    CuspidalDerivative F G → L.MultiplicityFree →
    divided (complexEnd F) (k+1) (packet s L) = 0 →
    (∀ j, (F^(k+1)) (single (s (L.label j)) 1) = 0) ∧
    ∀ q : U, ∑ j, (F^k) (single (s (L.label j)) 1) q ≤ k.factorial

end Langlands.Endoscopy.CoTempered
