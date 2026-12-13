import Langlands.Global.Adelic
import Langlands.Shimura.Unitary.SimilitudeGramConjugacy
import Langlands.Shimura.Unitary.SimilitudeHassePrinciple

/-! # Gram factorization over an extension of the ground field -/

noncomputable section

open Langlands.Global
open Langlands.GroupScheme.SU3Root (conjugation)
open scoped TensorProduct

namespace Langlands.Shimura.AlgebraInvolution

set_option autoImplicit false

/-- A symmetric unit over a number field extension which factors as a Gram
up to scalar after extending the adelic coefficients factors over the extension. -/
def ExtendedGramFactor : Prop :=
  ∀ (k M L B : Type) [Field k] [NumberField k] [Field M] [Algebra k M]
    [Algebra.IsQuadraticExtension k M] [Field L] [NumberField L] [Algebra k L]
    [FiniteDimensional k L] [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
    [FiniteDimensional M B] [Algebra.IsCentral M B] [IsSimpleRing B]
    (s : AlgebraInvolution k B),
    (∀ a : M, s (algebraMap M B a) = algebraMap M B (conjugation k M a)) →
    IsField (L ⊗[k] M) →
    ∀ y : (L ⊗[k] B)ˣ, s.baseChange L (y : L ⊗[k] B) = y →
      (∃ (w : ((L ⊗[k] Adeles k) ⊗[k] B)ˣ) (a : (L ⊗[k] Adeles k)ˣ),
        Units.map (changeCoefficients (A := B) (Algebra.TensorProduct.includeLeft :
          L →ₐ[k] L ⊗[k] Adeles k)).toMonoidHom y =
          (s.baseChange (L ⊗[k] Adeles k)).leftGram w * scalarUnits a) →
      ∃ (x : (L ⊗[k] B)ˣ) (c : Lˣ), y = (s.baseChange L).leftGram x * scalarUnits c

end Langlands.Shimura.AlgebraInvolution
