# Regular odd parameters and compactness of the seed fibre

The odd embedding of `squareTorus a` identifies the regular parameters, defined by
regularity of the square, with an open subset of the lifted torus. Every coset of the
lifted torus has an even representative because the block swap belongs to that torus.
The regular odd set is stable under its normalizer. Conjugation by an even representative
of the corresponding coset acts by twisted conjugation on the original parameter, and
regularity is preserved by equivariance of the norm.

For an ambient subgroup containing `U(n)`, `isCompact_seedFibre` realizes the fibre over
the odd image of `a` as the continuous image of a closed subset of `U(n) × squareTorus a`.
By `twistedConjugacyInK`, a conjugacy between unitary parameters can be realized by a
unitary conjugator. The coset over a fixed parameter is unique by the centralizer condition,
so the unitary conjugator gives the required point of the fibre. `regularOddParameterEquiv`
translates the parameter count in the extension to the original twisted-conjugacy count.

The compact conjugacy and normalizer descriptions implement the fibre count for the
compact twisted change of variables of Clozel and Labesse, printed p. 121, and the
Weyl multiplicity of Waldspurger, arXiv:1205.1100v2, §4.1, printed pp. 102–103.
