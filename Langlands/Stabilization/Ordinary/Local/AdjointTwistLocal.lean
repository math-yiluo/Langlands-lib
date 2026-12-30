import Langlands.Stabilization.Ordinary.Local.AdjointTwistComparison
import Langlands.GroupScheme.Rational.NumberFieldHasseKernelGalois
import Langlands.GroupScheme.GaloisCocycleRefinement
import Langlands.GroupScheme.LocalGroupIso
import Langlands.GroupScheme.Reductive.QuasiSplit

/-! # Finite descent and local isomorphisms of adjoint twists -/

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.Endoscopy
open Langlands.GroupScheme.NumberFieldHasseKernel Langlands.GroupScheme.GaloisCocycle
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.Local

/-- Recover a finite Galois presentation with the given coordinates. Wherever
the localized cocycle is a coboundary, the two groups become isomorphic. -/
def AdjointTwistLocalStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G A : GroupScheme (Spec (CommRingCat.of F))) (q : G ⟶ A) (hq : IsAdjointQuotient q)
    (a : TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F) (GeometricPoints A)),
    IsLocallyConstant a.val →
    ∀ (H : GroupScheme (Spec (CommRingCat.of F)))
      (e : baseChanged F (AlgebraicClosure F) H ≅ baseChanged F (AlgebraicClosure F) G),
      IsAdjointTwist F (AlgebraicClosure F) hq a H e →
      (∃ (E : IntermediateField F (AlgebraicClosure F)) (_ : FiniteDimensional F E)
        (_ : IsGalois F E) (c : LocalGroupIso G H (cover F E)) (θ : Cocycle A (cover F E)),
        c.HasDiscrepancy hq.innerAction θ ∧
        TwistedConjugacy.schemeValues (θ.refine (coverMap F E (AlgebraicClosure F))) = a ∧
        ∀ h : GeometricPoints H, c.toFun (coverMap F E (AlgebraicClosure F))
          (twistChart F (AlgebraicClosure F) e h) = h) ∧
      ∀ (L : Type) [Field L] [Algebra F L] (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L),
        IsLocallyTrivialAt A L j a →
          Nonempty (baseChanged F L G ≅ baseChanged F L H) ∧
          (IsQuasiSplit G → IsQuasiSplit (baseChanged F L H))

end Langlands.Stabilization.Ordinary.Local
