# Canonical translations on the norm-one quotient

`canonicalNormOneProjection` takes the second coordinate of the inverse of `intrinsicNormOneDecomposition`. It is a homomorphism, fixes norm-one points, and satisfies $g=a\,\mathrm{pr}(g)$ for some $a$ in the positive split centre.

The homeomorphism from the norm-one rational quotient to the canonical quotient is induced by inclusion. For a norm-one representative $x$, the factorization of $xg$ gives the same canonical class as $x\,\mathrm{pr}(g)$, since the positive factor belongs to the subgroup defining the canonical quotient. This proves `canonicalNormOneQuotientHomeomorph_rightTranslate`.

`canonicalNormOnePullback` is the linear isometry obtained by composing with that measure-preserving homeomorphism. The commutation formula passes to classes by composing almost-everywhere equalities with the measure-preserving maps on both quotients. Finally `canonicalNormOnePullback_inverse_sum` uses linearity and preservation of inversion to transport a finite weighted inverse-translate eigenvector equation along any group homomorphism into the adelic group.
