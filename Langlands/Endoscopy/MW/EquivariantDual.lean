import Langlands.Endoscopy.MW.AdaptedDual
import Langlands.Endoscopy.MW.DualTwist

/-! # An equivariant embedding of the complex dual of a twisted Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.SplitExistence.ChevalleyData
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open LocalDuality Nonstandard Ngo

attribute [local instance] starActionBaseChangeAffine

/-- A single embedding of the whole dual Levi intertwines the Galois and twist
operators. Its differential takes the simple pinning vectors to simple pinning vectors. -/
def EquivariantDualStatement : Prop :=
  ∀ {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} {A : ParabolicPair G} [IsAffineHom G.X.hom] [IsAffineHom A.M.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType A.M.X.hom]
    (p : AdaptedPinning (AlgebraicClosure F) A) (o : A.Origin θ)
    (d : GaloisPinningData F (AlgebraicClosure F) G) (q : GaloisPinningData F (AlgebraicClosure F) A.M),
    let P := pinningDatum d
    let D := pinningDatum q
    let u := p.push d q
    ∃ x : P.X, (∀ i ∈ P.simple, 0 ≤ P.datum.coroot' i x) ∧
      (∀ i, P.datum.coroot' ((p.transport d).indexEquiv i) x = 0 ↔ p.pin.rootDatum.root' i p.ν = 0) ∧
      (∀ σ, (pinningStar d σ).val.weightEquiv x = x) ∧ ((pinnedTwist d θ)⁻¹).val.weightEquiv x = x ∧
      ∃ (j : complexDual D ⟶ complexDual P) (e : (complexPin D).torus ≅ (complexPin P).torus),
        IsClosedSubgroup j ∧ (Dynamic.centralizer (dualCocharacter P x)).IsRepresentedBy j ∧
        dualTorusInclusion D ≫ j = CommGroupScheme.groupHom e.hom ≫ dualTorusInclusion P ∧
        (∀ y : D.Y, e.inv ≫ charOf ℂ y = charOf ℂ (u y)) ∧
        (∀ t : DualTorus D, dualSection D t ≫ j.hom.hom =
          dualSection P (t.comp u.symm.toAddEquiv.toAddMonoidHom.toMultiplicative)) ∧
        (∀ a, ∃ b, Lie.targetMapLinear j (CommRingCat.of ℂ) ((complexPin D).pinning.rootVector a) =
          (complexPin P).pinning.rootVector b) ∧
        (∀ σ, (dualPinnedAction D (pinningStar q σ)).asIso.hom ≫ j =
          j ≫ (dualPinnedAction P (pinningStar d σ)).asIso.hom) ∧
        (dualSchemeTwist q o.actM).asIso.hom ≫ j = j ≫ (dualSchemeTwist d θ).asIso.hom

end Langlands.Endoscopy.MW
