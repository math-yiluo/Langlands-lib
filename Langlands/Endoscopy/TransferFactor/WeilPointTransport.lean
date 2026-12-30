import Langlands.Endoscopy.TransferFactor.WeilDatumEquivalence

/-! # Transport of endoscopic points and of the dual torus -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- Compatibility on tori for the group isomorphism in Langlands–Shelstad §1.2.
The dual isomorphism from the target to the source is conjugation by `x⁻¹`
in the image-subgroup presentation. The comparison uses a common torus of `G`. -/
def IsPointTransport {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H) (dJ : GaloisPinningData F K J)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (m : cocharacterLattice dJ.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    {n : ℕ} (jH : PinnedDualTorus dH →* ComplexGL n) (jJ : PinnedDualTorus dJ →* ComplexGL n)
    (x : ComplexGL n) (α : H ≅ J) : Prop :=
  ∃ (ρ : dH.toSplitPinning.torus ≅ dJ.toSplitPinning.torus)
    (k : affinePoints H (CommAlgCat.of F K)),
    (∀ t : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ dH.toSplitPinning.torus.toGrp.X,
      affinePointsTarget J α.inv (CommAlgCat.of F K) (basePoints F K J
        (t ≫ (CommGroupScheme.groupHom ρ.hom).hom.hom ≫ dJ.toSplitPinning.inclusion.hom.hom)) =
      k * basePoints F K H (t ≫ dH.toSplitPinning.inclusion.hom.hom) * k⁻¹) ∧
    (∀ y : cocharacterLattice dH.toSplitPinning.torus, m (y ≫ ρ.hom) = ℓ y) ∧
    ∀ t, jJ t = conjEmbedding x jH (t.comp (Preadditive.rightComp _ ρ.hom).toMultiplicative)

end Langlands.Endoscopy.TransferFactor.Weil
