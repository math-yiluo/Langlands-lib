import Langlands.Endoscopy.Weighted.RegularOrbit
import Langlands.Endoscopy.LocalDuality.PinnedCentre
import Langlands.GroupScheme.Lie.CocharacterTangent
import Langlands.GroupScheme.Lie.GaloisFixedDescent
import Langlands.GroupScheme.Reductive.QuasiSplit

/-! # Rational Lie elements in a geometric toral class -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open scoped _root_.CategoryTheory.MonObj

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- Two rational Lie elements are conjugate after extension of scalars. -/
def LieConjugateOver (K : Type) [Field K] [Algebra F K]
    (Y Y' : Additive (lieKernel G F)) : Prop :=
  ∃ g : Lie.AffinePoints G K,
    adjoint G K g (lieKernelMapLinear G (Algebra.ofId F K) Y) =
      lieKernelMapLinear G (Algebra.ofId F K) Y'

/-- The rational locus of a toral class. Characters are evaluated on
the dual-number point of the actual geometric maximal torus. -/
def stableToralClass (d : GaloisPinningData F K G)
    (X : ToralPoint (pinningDatum d) K) : Set (Additive (lieKernel G F)) :=
  {Y | ∃ t : lieKernel d.toSplitPinning.torus.toGrp K,
    (∀ χ, (Lie.characterValue χ t.val : DualNumber K).snd = X χ) ∧
    ∃ g : Lie.AffinePoints G K,
      adjoint G K g (lieKernelMapLinear G (Algebra.ofId F K) Y) =
        Additive.ofMul (Lie.kernelBaseChangeEquiv F K G K
          (Lie.targetMap d.toSplitPinning.inclusion K t))}

/-- The star action and the coefficient action preserve the full Weyl orbit. -/
def IsFixedToralClass [LocallyOfFiniteType G.X.hom] (d : GaloisPinningData F K G)
    (X : ToralPoint (pinningDatum d) K) : Prop :=
  ∀ σ : K ≃ₐ[F] K, (toralOrbit Set.univ X).IsFixedBy
    ((pinningStar d σ).val.weightEquiv) σ.toAddEquiv.toAddMonoidHom.toIntLinearMap

/-- Regular geometric Lie classes descend to at most one stable class.
For a quasi-split group each invariant regular orbit has a rational point. -/
def StableToralClassStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (d : GaloisPinningData F K G)
    (X : ToralPoint (pinningDatum d) K), ToralRegular X →
    ((stableToralClass d X).Nonempty → IsFixedToralClass d X) ∧
    (IsQuasiSplit G → IsFixedToralClass d X → (stableToralClass d X).Nonempty) ∧
    ∀ Y ∈ stableToralClass d X,
      (∀ Y', Y' ∈ stableToralClass d X ↔ LieConjugateOver K Y Y') ∧
      ∀ X', Y ∈ stableToralClass d X' ↔ toralOrbit Set.univ X = toralOrbit Set.univ X'


end Langlands.Endoscopy.Weighted
