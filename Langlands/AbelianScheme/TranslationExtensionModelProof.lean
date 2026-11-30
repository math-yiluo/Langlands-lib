import Langlands.AbelianScheme.TranslationExtensionModelOfOmegaMinimalOpen
import Langlands.AbelianScheme.OmegaMinimalOpenProof

/-! # A weak Néron model yields a model with the translation extension property

The theorem `translationExtensionModel` proves `TranslationExtensionModelStatement`: the
`ω`-minimal open part of the given weak Néron model is the required model.
-/

universe u

namespace Langlands.AbelianScheme

/-- An abelian variety over the fraction field of a discrete valuation ring `R` which has a
smooth separated model of finite type with the weak Néron mapping property has a smooth
separated faithfully flat model of finite type with the translation extension property
(Bosch, Lütkebohmert and Raynaud, *Néron Models*, §4.3, Propositions 2 and 4). The model is the
open part of the given weak Néron model provided by `omegaMinimalOpen`. -/
theorem translationExtensionModel : TranslationExtensionModelStatement.{u} :=
  OmegaMinimalOpen.translationExtensionModelStatement_of_omegaMinimalOpenStatement
    omegaMinimalOpen

end Langlands.AbelianScheme
