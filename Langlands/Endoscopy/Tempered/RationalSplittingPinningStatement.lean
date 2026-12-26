import Langlands.Endoscopy.Weighted.KostantGalois
import Langlands.Endoscopy.TransferFactor.SplittingInvariant

/-! # Rationality of the splitting on simple root groups and their tangent lines -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u

set_option maxHeartbeats 1200000 in
/-- The root-point and tangent-vector conditions on a splitting agree
in characteristic zero over the algebraic closure. -/
def RationalSplittingPinningStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero K] [IsAlgClosed K]
    (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom]
    [LocallyOfFiniteType M.X.hom] (P : GaloisPinningData F K M),
    IsRationalSplitting P ↔ ∀ σ : K ≃ₐ[F] K, KostantGalois.PreservesPinning σ P

end Langlands.Endoscopy.Tempered
