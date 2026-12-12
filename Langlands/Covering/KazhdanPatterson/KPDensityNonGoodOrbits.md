# Vanishing of anti-genuine orbital integrals

Li's discussion of good elements in §5.5 identifies the obstruction to an
anti-genuine orbital integral on a finite central cover. If goodness fails at
`γ`, there is an element whose projection commutes with the projection of `γ`
but whose conjugation changes `γ` by a nontrivial central coefficient.
`exists_conj_eq_inl_mul_of_not_good` extracts such an element and coefficient
using exactness of the cocycle extension.

`orbitQuotientLeftTranslate` is left multiplication by this element on the
quotient by the centralizer of `γ`. The map commutes with
right translations, so the pushforward of the quotient measure is a positive
scalar multiple of the original measure.
In `antiGenuine_orbitalIntegral_eq_zero_of_not_good`, the orbital function transforms
under the same map by the inverse of the genuine character at the central
coefficient. If the integral were nonzero, the character value would equal
the positive scalar. Its modulus is one, so it would be one, contrary to
faithfulness.

The proof uses the change-of-variables formula for the total Bochner integral
and applies to any regular nonzero right-invariant quotient measure given the
stated Haar measure on the centralizer. It has no regular semisimplicity
hypothesis.

[Wen-Wei Li, *La formule des traces pour les revêtements de groupes réductifs
connexes II. Analyse harmonique locale*, 2012, §5.5](https://archive.numdam.org/articles/10.24033/asens.2178/).
