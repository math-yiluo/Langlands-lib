# Left invariance of constant terms

`subgroupConstantTerm_mul_of_mem`: let `G` be an affine group scheme locally of finite type over a
number field `F`, `U` an affine group scheme and `j : U → G` a closed immersion such that the
rational quotient `AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range j)`, that is
`U(F) \ U(𝔸)`, is compact. Let `f` be a complex function on `G(𝔸)` with `f(j(γ) x) = f(x)` for
every rational point `γ` of `U` and every `x`. Then for every `v` in the adelic points of the image
of `j` and every `g`, `subgroupConstantTerm F j f (v g) = subgroupConstantTerm F j f g`.

## Proof

The constant term at `g` is the integral of `z ↦ f(z̃ g)` over the rational quotient with its
normalized measure `normalizedRationalQuotientHaarMeasure`, where `z̃` is the chosen representative
of the class `z`. By the invariance of `f`, the function `u ↦ f(u x)` on `U(𝔸)` descends to a
function `J x` on the quotient, and `J x (z) = f(z̃ x)`. Since `u (v g) = (u v) g`, the function
`J (v g)` is `J g` composed with right translation by `v` on the quotient
(`LeftCosetSpace.rightTranslate`). The Haar measure of `U(𝔸)` is right invariant by
`AdelicSubgroupPoints.haar_isMulRightInvariant_of_compactRationalQuotient`, so right translation
preserves the quotient measure by
`LeftCosetSpace.measurePreserving_rightTranslate_haarQuotientMeasure`, and hence its normalized
multiple. The two integrals are therefore equal.
