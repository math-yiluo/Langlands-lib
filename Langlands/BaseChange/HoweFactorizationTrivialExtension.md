# The degree-one extension in the ordinary Howe recurrence

Let \(K/F\) be a finite extension of \(p\)-adic fields and let \(E\) be
the bottom intermediate field of \(K/F\). The isomorphism \(F\simeq E\)
preserves the canonical order of \(p\), so the two fields have the same
absolute ramification index. The norm of the image of a unit \(a\in F^\times\)
is \(a^{[E:F]}=a\). Thus the actual norm subgroup is all of \(F^\times\),
the kernel of the trivial character.

For each intermediate field \(D\) of \(K/F\),
`howeBottomCompositumEquiv` identifies \(D\) with \(E D\) by inclusion.
It sends the singleton basis of \(D\) over itself to
`howeBottomCompositumBasis`. In this basis every coefficient of an
element is its inverse image in \(D\). The equivalence preserves the
canonical norm, so an element of \(E D\) is integral exactly when its
coefficient belongs to \(\mathcal O_D\).

`howeFactorizationTrivialExtension` records the hypotheses for the
degree-one specialization of the Howe recurrence used on the ordinary
side of the germ comparison. [Waldspurger (1991), §VII.2 and §VIII.1](https://doi.org/10.4153/CJM-1991-049-5)
