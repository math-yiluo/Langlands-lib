import Langlands.Endoscopy.TwistedTransferFactor.NormProjection
import Langlands.Endoscopy.TwistedTransferFactor.NormIndices

/-! # The norm characters on the quotient torus -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor FixedTorus LocalDuality SplittingFrame

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

/-- The image of a geometric point under the projection. -/
def normPoint {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
    {T U : CommGroupScheme (Spec (CommRingCat.of F))} (p : T ⟶ U)
    (t : TorusPoints K T) : TorusPoints K U :=
  t ≫ (CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map p)).hom.hom

/-- Descent, evaluation and the three systems of signed indices on the quotient. -/
def NormQuotientStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    {d : GaloisPinningData F K G} {α : G ≅ G} {B : TwistedPinning d α}
    {θ : T ≅ T} {i : T.toGrp ⟶ G} {a : splitCharacters F K T → Kˣ}
    (X : SplittingFrame B θ i a) (p : T ⟶ U), IsNormProjection θ p →
    let ρ := characterLattice.galoisRepresentation F K (subgroup θ)
    let τ := characterLattice.galoisRepresentation F K U
    ∃ N : splitCharacters F K (subgroup θ) → splitCharacters F K U,
      (∀ x, normPullback K p (N x) = X.rootSum x) ∧
      (∀ x t, Lie.characterValue (N x) (normPoint K p t) = X.normValue t x) ∧
      (∀ σ x, τ σ (N x) = N (ρ σ x)) ∧ (∀ x, N (-x) = -N x) ∧
      ∀ (t : TorusPoints K T)
        (s : DualPoints ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)),
        RationalModuloTwist K θ t → GaloisModuloTwist K θ s →
        let D := X.rootValues t s
        let R := indivisible D.R
        SignedIndex ρ τ R (fun _ => 1) N ∧
        SignedIndex ρ τ R D.gScale (scaledRoot N D.gScale) ∧
        SignedIndex ρ τ R D.hScale (scaledRoot N D.hScale) ∧
        indexImage R D.hScale (scaledRoot N D.hScale) =
          (D.R.filter (ComesFromH D.R D.n)).image (scaledRoot N D.gScale)

end Langlands.Endoscopy.TwistedTransferFactor
