import Langlands.Endoscopy.TwistedTransferFactor.SplittingFormula

/-! # Existence and uniqueness of the pinned normalizer decomposition -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Every pair of frames admits a unique path above each Galois element.
Both its label and its torus value vary locally constantly. -/
def SplittingDecompositionStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {d : GaloisPinningData F K G} {α : G ≅ G} {B : TwistedPinning d α}
    {θ : T ≅ T} {i : T.toGrp ⟶ G} {a : splitCharacters F K T → Kˣ}
    (X Y : SplittingFrame B θ i a),
    (∀ σ : K ≃ₐ[F] K, Nonempty (SplittingPath X Y σ) ∧ Subsingleton (SplittingPath X Y σ)) ∧
    ∀ P : ∀ σ : K ≃ₐ[F] K, SplittingPath X Y σ,
      IsLocallyConstant (fun σ => (P σ).w) ∧ IsLocallyConstant (fun σ => (P σ).value)

end Langlands.Endoscopy.TwistedTransferFactor
