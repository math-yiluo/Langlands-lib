import Langlands.Endoscopy.Rigid.Global.CanonicalClass
import Langlands.Endoscopy.Rigid.Global.Transgression

/-! # Surjectivity of global evaluation in finite coefficients

Kaletha, *Global rigid inner forms*, §3.3, (3.10) and its interpretation
by evaluation on any lift of the distinguished finite classes.
-/

namespace Langlands.Endoscopy.Rigid.Global

open Galois

universe u v

/-- Every degree-two class of a finite discrete Galois module is obtained
by evaluating the extension class on an equivariant band homomorphism. -/
def ThetaSurjectivityStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))
    (S : Tower F), S.Admissible ι → ∀ (E : PExtension ι), E.toClass.FiniteCondition →
    ∀ (A : Type v) [CommGroup A] [Finite A] [MulDistribMulAction Gal(AlgebraicClosure F/F) A],
      (∀ a : A, IsLocallyConstant fun σ : Gal(AlgebraicClosure F/F) => σ • a) →
      Function.Surjective (transgression (Z := (⊤ : Subgroup A)) E)

end Langlands.Endoscopy.Rigid.Global
