# Galois restriction in a Howe factorization compositum

Let \(K/F\) be a field extension, let \(E/F\) be a finite Galois subextension,
and let \(D\) be any intermediate field. The compositum \(ED\) is Galois
over \(D\). The theorem `howeFactorizationCompositumRestriction` proves
that restriction from \(\operatorname{Gal}(ED/D)\) to
\(\operatorname{Gal}(E/F)\) is injective and that its image is the subgroup
fixing \(E\cap D\) pointwise.

The proof realizes \(E\) and \(D\) as subfields of \(ED\). An automorphism
fixing both belongs to the fixing subgroup of their supremum, which is the
whole compositum. This proves injectivity. An element of \(E\) is fixed by
the restriction image exactly when its image in \(ED\) is fixed by every
\(D\)-automorphism. Since \(ED/D\) is Galois, this is equivalent to membership
in \(D\). The Galois correspondence on \(E/F\) identifies the restriction
image with the fixing subgroup of this fixed field.

The result gives the extension criterion for the coefficient involution
used to compare the two resultant orders in [Waldspurger (1991),
§VII.3(ii), p. 889](https://doi.org/10.4153/CJM-1991-049-5).
