import Langlands.GroupScheme.Reductive.StarAction
import Langlands.GroupScheme.Lie.WeightSupportGalois

/-! # Rational simple root vectors on a prescribed chamber -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme

universe u

/-- Galois transports each chosen vector to the chosen vector for the
transported simple root. -/
def DiagramRationalVectors {F K : Type u} [Field F] [Field K] [Algebra F K]
    {D : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom D.X.hom]
    (d : GaloisPinningData F K D) : Prop :=
  ∀ (σ : K ≃ₐ[F] K) (a : d.base.support), ∃ b : d.base.support,
    characterLattice.galoisRepresentation F K d.torus σ (d.rootDatum.root a) =
      d.rootDatum.root b ∧
    Lie.baseChangeGaloisEquiv F K D σ (d.pinning.rootVector a) = d.pinning.rootVector b

/-- Complete the given rational chamber to a rational pinning by changing
only the trivializations of its simple root spaces. -/
def DiagramRationalPinningStatement : Prop :=
  ∀ {F K : Type u} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {D : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom D.X.hom]
    [LocallyOfFiniteType D.X.hom] (d : GaloisPinningData F K D),
    (∀ σ, d.galoisAction σ = (d.starAction σ).val) →
    ∃ v : RootPinning (T := d.toSplitPinning.torus) d.toSplitPinning.inclusion
      d.rootDatum d.base, DiagramRationalVectors (D := D) (F := F) (K := K)
        { d with pinning := v }


end Langlands.Endoscopy.Weighted
