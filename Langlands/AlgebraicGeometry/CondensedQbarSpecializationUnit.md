# Normalization of specialization on the coefficient module

For a prime \(\ell\) and a scheme \(X\), `condensedQbarOne` is the
section of the condensed coefficient ring obtained by applying the
unit of its underlying presheaf of monoids to the integer one. Here the
monoids are internal to abelian groups.

`CondensedQbarSpecializationUnitStatement` asserts that for every
geometric lift on a pro-étale object, the germ of this section has
coordinate one in the canonical coordinates `fiberRegularCoordinates`
on the fibre of the regular module. It also asserts that for any
morphism of the chosen site points, a natural linear transformation
transporting germs along that morphism acts as the identity in these
coordinates on the regular module. This assertion about a given
transformation requires no Noetherian hypothesis.

The normalization is needed when comparing values of the local
\(\overline{\mathbf Q}_\ell\)-valued alternating form in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §7.1.4 (p. 112),
under the specialization of Lemma 7.7.5 (p. 130). The statement
concerns the target of the pairing alone.
