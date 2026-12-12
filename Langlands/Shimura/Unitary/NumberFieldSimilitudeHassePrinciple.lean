import Langlands.Shimura.Unitary.SimilitudeGramDescent
import Langlands.GroupScheme.Examples.SU3RootParametersQuadratic

/-! # The number-field Hasse principle for similitudes of the second kind -/

set_option autoImplicit false

open AlgebraicGeometry NumberField
open Langlands.GroupScheme Langlands.GroupScheme.SU3Root

namespace Langlands.Shimura.AlgebraInvolution.SchemeModel

universe u

/-- A similitude cocycle on a finite Galois cover of a number field is trivial if
its pullbacks to all completions are trivial. The algebra is central simple over
its quadratic centre and the involution acts on that centre by conjugation. -/
def NumberFieldSimilitudeHassePrinciple : Prop :=
  ∀ (k M B E I : Type u) [Field k] [NumberField k] [Field M] [Algebra k M]
    [Algebra.IsQuadraticExtension k M] [Ring B] [Algebra M B] [Algebra k B]
    [IsScalarTower k M B] [FiniteDimensional M B] [Algebra.IsCentral M B] [IsSimpleRing B]
    [Field E] [Algebra k E] [FiniteDimensional k E] [IsGalois k E] [Fintype I]
    (b : Module.Basis I k B) (σ : AlgebraInvolution k B),
    (∀ a : M, σ (algebraMap M B a) = algebraMap M B (conjugation k M a)) →
    ∀ ξ : Cocycle (groupScheme b σ) (GaloisCocycle.cover k E), ξ.LocallyTrivial → ξ.IsTrivial

end Langlands.Shimura.AlgebraInvolution.SchemeModel
