import Langlands.Endoscopy.MW.AlignedNorm
import Langlands.Endoscopy.MW.MatrixTriplet

/-! # The norm attached to a matrix datum and its transfer factor chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Nonstandard Ngo LocalDuality Data Parameter SimultaneousTransfer TransferFactor
attribute [local instance] geometricAffine

/-- Pinning coordinates for a complex dual group in a matrix realization. -/
abbrev realizedTorus {P : BasedDatum.{0,0,0}} {n : ℕ}
    (R : MatrixRepresentation (complexDual P) (Fin n)) : TorusMatrix P n :=
  R.restrict (dualTorusInclusion P)

/-- The geometric norm, together with the conjugation and torus coordinate
of the endoscopic element in the original matrix chart. -/
structure MatrixNorm {F : Type} [Field F] [CharZero F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom]
    {d : GaloisPinningData F (AlgebraicClosure F) G} {θ : G ≅ G}
    {W : Type} [Group W] [TopologicalSpace W]
    {ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)}
    (C : MatrixChart d ρ θ) {a : W → ComplexGL C.L.n} (D : EndoscopicDatum C.L a)
    (d' : GaloisPinningData F (AlgebraicClosure F) H)
    (S : MatrixRepresentation (DualGroup d') (Fin C.L.n)) where
  x : DualPoints d
  s : DualTorus (pinningDatum d)
  coordinate : (C.R.rationalMatrix x)⁻¹ * D.s * C.R.rationalMatrix x =
    C.R.rationalMatrix (dualSection (pinningDatum d) s) * C.L.twist
  centralizer : (realizedTorus (P := pinningDatum d)
      (C.R.restrict ((DualGroup d).innerIso x).hom)).rationalMatrix.range =
    C.L.dual ⊓ Subgroup.centralizer ((realizedTorus (P := pinningDatum d') S).rationalMatrix.range : Set _)
  aligned : AlignedNorm d d' θ (realizedTorus (C.R.restrict ((DualGroup d).innerIso x).hom))
    (realizedTorus S)

/-- Construct the geometric norm from closed realizations. For any such norm,
the two dual splittings on the original torus embeddings give a dual chart
using its precise conjugating element and torus coordinate. -/
def MatrixNormStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom]
    {d : GaloisPinningData F (AlgebraicClosure F) G} {θ : G ≅ G}
    {W : Type} [Group W] [TopologicalSpace W]
    {ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)}
    (C : MatrixChart d ρ θ) {a : W → ComplexGL C.L.n} (D : EndoscopicDatum C.L a)
    (d' : GaloisPinningData F (AlgebraicClosure F) H)
    (S : MatrixRepresentation (DualGroup d') (Fin C.L.n)),
    IsClosedSubgroup S → S.rationalMatrix.range = D.dual →
    Nonempty (MatrixNorm C D d' S) ∧
      ∀ M : MatrixNorm C D d' S,
        let N := M.aligned.N.chart
        let j := C.R.rationalMatrix.comp (dualSection (pinningDatum d))
        let j' := S.rationalMatrix.comp (dualSection (pinningDatum d'))
        (∃ x σ, IsDualSplitting C.L.group N.P.rootDatum N.P.base j x σ) →
        (∃ x σ, IsDualSplitting D.group N.Q.rootDatum N.Q.base j' x σ) →
        ∃ E : TwistedTransferFactor.DualChart N D,
          E.jG = j ∧ E.jH = j' ∧ E.g = (C.R.rationalMatrix M.x)⁻¹ ∧ E.s = M.s

end Langlands.Endoscopy.MW
