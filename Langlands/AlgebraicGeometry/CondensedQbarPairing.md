# Specialization of alternating forms with condensed coefficients

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.1.4
(pp. 111–112), asks for an alternating form on the Tate module locally
in the étale topology, with prescribed radical at every geometric point.
In the proof of Lemma 7.7.5 (p. 130), one compares such forms by
specialization. The following statement isolates the comparison on a
base where the pairing is given.

Let \(X\) be a scheme with Noetherian underlying space, let \(\ell\)
be prime, and let \(M\) be a module over the condensed
\(\overline{\mathbf Q}_\ell\) coefficient sheaf on the pro-étale site.
`CondensedQbarPairing` is a natural family of biadditive maps from
two copies of the sections of \(M\) to the coefficient sections.
The tensor product in this description is over \(\mathbf Z\) on each
object of the site. `IsAlternatingCoefficientPairing` requires vanishing
on the diagonal and linearity in each variable for the actions of
continuous coefficient functions on \(X\) valued in a finite intermediate
field. These actions include all constant scalars.

`CondensedQbarPairingStatement` asserts that under these hypotheses
there is a unique bilinear form on each chosen geometric fibre such
that on two germs represented at the same lift its value is the germ
of the paired sections, expressed in canonical coefficient coordinates.
This identity is `IsGeometricFiberPairing`, with the scalar given by
`coefficientGermValue`. Each form is alternating. For any morphism of
the chosen site points, any linear natural transformation transporting
germs along that morphism preserves the two forms.

This is a consequence of the tensor comparison for stalks, the scalar
action on geometric fibres and normalization on the regular module.
The identification of the radical with the affine Tate space is a
separate geometric condition.
