import Langlands.Endoscopy.MW.AdaptedFace
import Langlands.Endoscopy.MW.DualFace

/-! # The dual of a rational twisted Levi in pinnings with rational maximal tori -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.SplitExistence.ChevalleyData
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open LocalDuality Nonstandard Ngo

attribute [local instance] starActionBaseChangeAffine

/-- Push cocharacters from the supplied Levi pinning to the supplied ambient
pinning through the common torus of the adapted pair. -/
def AdaptedPinning.push {F : Type} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} {A : ParabolicPair G}
    [IsAffineHom G.X.hom] [IsAffineHom A.M.X.hom]
    (p : AdaptedPinning (AlgebraicClosure F) A) (d : GaloisPinningData F (AlgebraicClosure F) G)
    (q : GaloisPinningData F (AlgebraicClosure F) A.M) :
    (pinningDatum q).Y ≃ₗ[ℤ] (pinningDatum d).Y :=
  let b := basedTransport p.levi.toSplitPinning q.toSplitPinning (Iso.refl _)
  b.coweightEquiv.trans (p.transport d).coweightEquiv.symm

/-- The dual Levi is the full cocharacter centralizer with its specified torus.
The torus identification respects both pinned actions. -/
def AdaptedDualStatement : Prop :=
  ∀ {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} {A : ParabolicPair G} [IsAffineHom G.X.hom] [IsAffineHom A.M.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType A.M.X.hom]
    (p : AdaptedPinning (AlgebraicClosure F) A) (o : A.Origin θ)
    (d : GaloisPinningData F (AlgebraicClosure F) G) (q : GaloisPinningData F (AlgebraicClosure F) A.M),
    let P := pinningDatum d
    let D := pinningDatum q
    let u := p.push d q
    (∀ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) y,
      u ((pinningStar q σ).val.coweightEquiv y) = (pinningStar d σ).val.coweightEquiv (u y)) ∧
    (∀ y, u (((pinnedTwist q o.actM)⁻¹).val.coweightEquiv y) =
      ((pinnedTwist d θ)⁻¹).val.coweightEquiv (u y)) ∧
    ∃ x : P.X, (∀ i ∈ P.simple, 0 ≤ P.datum.coroot' i x) ∧
      (∀ i, P.datum.coroot' ((p.transport d).indexEquiv i) x = 0 ↔ p.pin.rootDatum.root' i p.ν = 0) ∧
      (∀ σ, (pinningStar d σ).val.weightEquiv x = x) ∧ ((pinnedTwist d θ)⁻¹).val.weightEquiv x = x ∧
      ∃ (j : complexDual D ⟶ complexDual P) (e : (complexPin D).torus ≅ (complexPin P).torus),
        IsClosedSubgroup j ∧ (Dynamic.centralizer (dualCocharacter P x)).IsRepresentedBy j ∧
        dualTorusInclusion D ≫ j = CommGroupScheme.groupHom e.hom ≫ dualTorusInclusion P ∧
        (∀ y : D.Y, e.inv ≫ charOf ℂ y = charOf ℂ (u y)) ∧
        ∀ t : DualTorus D, dualSection D t ≫ j.hom.hom =
          dualSection P (t.comp u.symm.toAddEquiv.toAddMonoidHom.toMultiplicative)

end Langlands.Endoscopy.MW
