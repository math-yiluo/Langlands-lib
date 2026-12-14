# Faithfulness after clearing p-adic denominators

`virtualCrystalInjection` identifies the p-adic extension of the rational
Hom space with the localization of the integral p-adic extension using
`TensorProduct.AlgebraTensorModule.cancelBaseChange` twice. Tensor induction
on the integral space identifies its comparison with base change of the
Dieudonné map of the tower morphism. A second tensor induction shows that
the prescribed formula on scaled integral morphisms forces compatibility
with every p-adic scalar.

For an element of the kernel, clear denominators by `IsLocalizedModule.surj`.
Its integral numerator then acts by zero after extending the Witt module to
the fraction field. The Witt module is free, so localization detects the
zero map. The injectivity of `DieudonneRealization.mapHom` and then
`virtualTowerInjection` force the numerator to vanish. The denominator is
nonzero in the p-adic field, giving the result.
