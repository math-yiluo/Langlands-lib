# Ampleness of a fibre-dense affine Cartier complement over a DVR

`dvrCartierComplementAmple` proves `DvrCartierComplementAmpleStatement`.
Let `R` be a strictly Henselian discrete valuation ring, and `G` a smooth,
separated, quasi-compact group scheme over `Spec R`. Let `U` be an affine
open of `G` that is dense in every fibre, and `D` an effective Cartier
divisor on `G` whose support is the complement of `U`. Then the line
bundle `O_G(D)` is ample.

## Proof

The scheme `G` is quasi-compact and separated, since its structure
morphism to the affine base is. So the criterion
`EffectiveCartierDivisor.isAmple_of_symmetric_translates` of
`CartierComplementTranslationAmple` applies. It remains to find, for
each point `x` of `G`, an automorphism `t` and `n > 0` such that `t(x)`
and `t⁻¹(x)` lie in `U`, together with an isomorphism
`(t^* O_G(D))^{⊗ n} ⊗ ((t⁻¹)^* O_G(D))^{⊗ n} ≅ O_G(D)^{⊗ (n + n)}`.

First choose an integral open neighbourhood `V` of the unit section
with geometrically integral fibres. Then choose an affine open `W ⊆ V`
containing the value of the unit section at the closed point. It
contains the whole unit section, because every point of `Spec R`
specializes to the closed point. The fibres of `W` are nonempty open
subschemes of the integral fibres of `V`, hence integral and in
particular connected. A smooth morphism with a section and connected
fibres has geometrically integral fibres, by
`geometricallyIntegral_of_smooth_connectedFibres_section`.
So `W` is an affine smooth scheme over `Spec R` with geometrically
integral fibres, and the unit section lifts to `W`.

Given `x`, the selection theorem `SymmetricTranslation.exists_dvr_symmetric_mulRight`
gives a section `a` of `G` with values in `W`, such that right
translation by `a` and its inverse send `x` into `U`. The section `a`
lifts to `W`. Then
`SymmetricTranslationFamily.exists_symmetricTranslationPower_of_affineParameter`,
applied to `W`, the lifts of the unit and of `a`, and `O_G(D)`, gives the
required `n` and isomorphism for the translation `t` by `a`.

This is the ample divisor construction of Bosch, Lütkebohmert and
Raynaud, *Néron Models* (1990), §6.4, Proposition 2, printed
pp. 153–154, with the comparison of translates from §6.3.
