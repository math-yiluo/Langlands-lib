# `H¹ = 1` on quintic Galois covers for quasi-split \(E_8\) over totally complex number fields

Module: `Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE8QuinticProof`.

`numberFieldTotallyComplexTypeE8Quintic` proves
`NumberFieldTotallyComplexTypeE8QuinticStatement.{u}` (module
`Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE8TowerInputs`) in every
universe `u`. Let \(K\) be a totally complex number field and \(G\) a quasi-split, simply
connected, absolutely almost-simple group of type \(E_8\) over \(K\): an affine, locally
finite-type group scheme over \(\operatorname{Spec} K\) with Tits index data whose simple
vertices are numbered by `CartanMatrix.E 8`. Then every cocycle of \(G\) on a Galois field
cover \(\operatorname{Spec} L\to\operatorname{Spec} K\) of degree \(5\) is trivial, that is,
the coboundary of one point of \(G\) over \(\operatorname{Spec} L\).

## Proof

The proof is a specialization; it adds no new argument. The statement has the same
hypotheses as `NumberFieldTotallyComplexQuasiSplitTypeE8Statement` (module
`Langlands.GroupScheme.Rational.NumberFieldTypeE8TotallyComplexInputs`), which asserts the
same conclusion for every finite Galois field cover, together with the extra hypothesis
\([L:K] = 5\). The proof introduces all hypotheses and applies
`numberFieldTotallyComplexQuasiSplitTypeE8` (module
`Langlands.GroupScheme.Rational.NumberFieldTotallyComplexQuasiSplitTypeE8Proof`), which
proves `NumberFieldTotallyComplexQuasiSplitTypeE8Statement`, to \(K\), \(G\), its Tits index
data and numbering, the hypotheses on \(G\), the field \(L\) and the cocycle. The degree
hypothesis is not used.

The proof of `numberFieldTotallyComplexQuasiSplitTypeE8` treats covers of degree \(2\), \(3\)
and \(5\) and then all finite Galois covers through a cyclotomic tower; its own Markdown page
describes that argument. Its degree-\(5\) case is
`numberFieldTotallyComplexTypeE8Quintic_of_isotropicTwistVanishing` (module
`Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE8QuinticIsotropicReduction`),
applied to the vanishing on covers of degree \(2\) and \(3\) and to the vanishing for
cocycles whose twist contains a closed copy of \(\mathbb G_m\); the latter is
`numberFieldTotallyComplexTypeE8IsotropicTwistVanishing_of_splitLine` (module
`Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE8IsotropyReduction`), from the
reduction of such twists to centralizers of split lines and the vanishing for these
centralizers.

## Origin

This is the case \(p = 5\) of Chernousov's Theorem 6.29 (V. Chernousov, 1989) for the
quasi-split simply connected group of type \(E_8\) over a totally imaginary number field,
following V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory* (Academic
Press, 1994), §6.8: Theorem 6.29 is stated on printed p. 378, and the case \(p = 5\) is
treated on printed pp. 386–396 (PDF pp. 396–406).
