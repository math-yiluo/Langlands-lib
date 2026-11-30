import Langlands.AbelianScheme.TranslationExtension.NeronSolution
import Langlands.AbelianScheme.TranslationExtensionModelProof

/-! # A weak Néron model yields a birational group law whose solutions are Néron models

The theorem `neronModelOfWeakNeronModel` proves `NeronModelOfWeakNeronModelStatement`.
-/

universe u

namespace Langlands.AbelianScheme

/-- Let `B` be an abelian variety over the fraction field `K` of a discrete valuation ring
`R` with a smooth separated model `W` of finite type which has the weak Néron mapping
property. Then `B` has a smooth separated faithfully flat model `X` of finite type with an
`R`-birational group law `m` which is defined on the whole generic fibre of `X ×_R X`,
where both universal translations map onto the generic fibre, and every solution of `m`
containing all of `X` has the Néron mapping property (Bosch, Lütkebohmert and Raynaud,
*Néron Models*, §4.3, Propositions 4 and 5, and §4.4, Corollary 4). The model `X` is the
one given by `translationExtensionModel`. -/
theorem neronModelOfWeakNeronModel : NeronModelOfWeakNeronModelStatement.{u} :=
  TranslationExtension.neronModelOfWeakNeronModel_of_translationExtensionModel
    translationExtensionModel

end Langlands.AbelianScheme
