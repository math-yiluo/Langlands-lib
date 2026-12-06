# The natural specialization quotient on the origin trait

Let \(j\colon\eta_0\to T_0\) be the generic open immersion. The functorial cone of
the structural adjunction counit on \(T_0\) is the extension by zero of its generic
restriction. Restriction of sections to the closed point is invertible by
`traitLowerShriekSectionsVanishing`, so the counit of \(Dj_!\dashv Lj^*\)
gives this comparison naturally for all input complexes.
`traitSpecializationCounitQuotient` composes the second arrow of the functorial
counit triangle with the inverse of that comparison.

`traitSpecializationCounitQuotient_app_comp` compares the natural quotient with
the second arrow of the chosen specialization triangle. The triangle isomorphism
is the identity on the second vertex. Naturality of the \(Dj_!\dashv Lj^*\)
counit on its third vertex gives the equality of quotient maps after transport
by the isomorphism of generic cones.

`isIso_chartConeMaps_map_traitSpecializationCounitQuotient` applies the
identity-chart vanishing-cycles functor to this equality. Here \(k\) is a
finite field, \(\ell\) is a prime different from \(\operatorname{char} k\),
and the input is a bounded constructible \(\overline{\mathbf Q}_\ell\)-complex
on \(T_0\). The chosen quotient gives an isomorphism by
`isIso_chartConeMaps_map_traitSpecializationQuotient`. Functoriality cancels the
comparison isomorphism and gives invertibility for the natural quotient.

This construction realizes the arithmetic specialization quotient used in
Laumon (1987), (2.3.2), using the specialization triangle in Fu (2014),
Lemma 4.1 and its proof. The functorial cone and the open–closed localization
counit give the natural arrow needed to apply the vanishing-cycles construction
of SGA 7 XIII, (1.4.2).
