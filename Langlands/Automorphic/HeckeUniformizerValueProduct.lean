import Langlands.Automorphic.LocalDeterminantCharacter

/-! # Uniformizer values of products of Hecke characters -/

namespace Langlands.Global.HeckeCharacter

/-- The canonical uniformizer value of a product of Hecke characters is the product of the
values. -/
theorem finiteUniformizerValue_mul {K : Type*} [Field K] [NumberField K]
    (χ ψ : HeckeCharacter K) (v : FinitePlace K) :
    (χ * ψ).finiteUniformizerValue v = χ.finiteUniformizerValue v * ψ.finiteUniformizerValue v :=
  rfl

end Langlands.Global.HeckeCharacter
