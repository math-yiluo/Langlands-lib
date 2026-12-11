# Embeddings of unramified extensions compatible with the base field

Let \(F\) be a nonarchimedean local field of characteristic zero, \(\breve{\mathcal O}\)
the completed maximal unramified integers `Integers F`, \(\breve F\) its fraction
field and \(\mathrm{Fr}\) arithmetic Frobenius on \(\breve F\)
(`fractionArithmeticFrobenius F`). A finite unramified extension \(B\) of \(F\) of
degree \(m\) is realized inside \(\breve F\) as the fixed field of \(\mathrm{Fr}^m\),
and \(\mathrm{Fr}\) restricts to a generator of \(\mathrm{Gal}(B/F)\). The structure
`FrobeniusFieldEmbedding F B m c` of the module
`Langlands.BaseChange.Unitary.FrobeniusCompletionEmbedding` records such a
realization for a given automorphism \(c\) of \(B\): a field map
\(B\to\breve F\) that is a topological embedding, carries the integers of \(B\) into
\(\breve{\mathcal O}\) and reflects integrality, has image the fixed field of
\(\mathrm{Fr}^m\), and intertwines \(c\) with \(\mathrm{Fr}\).

This file produces such a realization in which \(c\) is an \(F\)-algebra
automorphism generating \(\mathrm{Gal}(B/F)\) and the field map restricts, on the
integers of \(F\), to the canonical map \(\mathcal O_F\to\breve{\mathcal O}\).
The second condition makes the embedding \(F\)-linear, as needed when the
coordinates over \(\breve F\) of an algebra defined over \(F\) are compared with
its \(F\)-structure, as in R. E. Kottwitz, *Base change for unit elements of Hecke
algebras*, Compositio Math. 60 (1986), §1, printed pp. 240–244
(`kottwitz-1986-base-change-unit-elements`).

## Statements

- `completedBaseIntegerMap F`: the canonical map from the integers of \(F\)
  (`baseIntegers F`) to \(\breve F\), through \(\mathcal O_F\to\breve{\mathcal O}\).
- `ringHom_eq_of_baseIntegers`: two ring homomorphisms from \(F\) to a field that
  agree on the integers of \(F\) agree on \(F\).
- `fractionArithmeticFrobenius_pow_integers`: on \(\breve{\mathcal O}\subset\breve F\),
  \(\mathrm{Fr}^m\) on \(\breve F\) restricts to the \(m\)-th power of arithmetic
  Frobenius of \(\breve{\mathcal O}\).
- `exists_linearFrobeniusFieldEmbedding`: let \(B\) be a nonarchimedean local field
  that is a finite extension of \(F\) of degree \(m>0\), with continuous structure
  map and whose normalized discrete valuation restricts to that of \(F\) (so
  \(B/F\) is unramified). Then there are an \(F\)-algebra automorphism \(c\) of \(B\)
  and a `FrobeniusFieldEmbedding F B m c` whose field map \(T\) satisfies:
  every \(F\)-algebra automorphism of \(B\) is a power \(c^r\), and
  \(T(x)=\) `completedBaseIntegerMap F x` for every integer \(x\) of \(F\).

## Proofs

`ringHom_eq_of_baseIntegers`: every \(x\in F\) has \(x\) or \(x^{-1}\) integral,
and ring homomorphisms between fields commute with inversion.

`fractionArithmeticFrobenius_pow_integers`: \(\mathrm{Fr}\) on \(\breve F\) is the
extension of arithmetic Frobenius of \(\breve{\mathcal O}\) to the fraction field
(`IsFractionRing.ringEquivOfRingEquiv`); this extension is a monoid homomorphism
on ring automorphisms, so it commutes with powers.

`exists_linearFrobeniusFieldEmbedding` follows the construction of the private
lemma behind `nonempty_frobeniusFieldEmbedding_one` and
`nonempty_frobeniusFieldEmbedding_two` in
`Langlands.BaseChange.Unitary.FrobeniusCompletionEmbedding`, with the automorphism
\(c\) produced instead of prescribed. The fixed-point theorem
`fixedPoints_arithmeticFrobenius_pow` gives, for the degree \(m\), an unramified
Galois subfield \(E\) of the separable closure of \(F\) of degree \(m\), injective
maps \(i\) from its integers to \(\breve{\mathcal O}\) and \(j:E\to\breve F\), and an
automorphism \(\tau\) generating \(\mathrm{Gal}(E/F)\), such that \(i\) and \(j\)
are compatible, \(j\) intertwines \(\tau\) with \(\mathrm{Fr}\), \(i\) restricts to
the canonical map on the integers of \(F\), and the images of \(i\) and \(j\) are the
fixed points of \(\mathrm{Fr}^m\) (`FrobeniusFixedExtension`). By
`exists_arithmeticUnramified_algEquiv`, \(B\) is \(F\)-isomorphic, through some
\(e\), to an unramified subfield of the separable closure, which is \(E\) by
`finiteUnramified_eq_of_finrank` since both have degree \(m\). Then
\(c=e^{-1}\tau e\) generates \(\mathrm{Gal}(B/F)\), and \(T=j\circ e\).

The integer map is \(i\) composed with the isomorphism of integer rings induced by
\(e\) (`ringOfIntegersEquiv`, `spectralFiniteExtensionIntegerEquiv`). Reflection of
integrality: if \(T(b)\) is the image of \(z\in\breve{\mathcal O}\), then \(T(b)\)
is fixed by \(\mathrm{Fr}^m\), hence so is \(z\) (by
`fractionArithmeticFrobenius_pow_integers` and injectivity of
\(\breve{\mathcal O}\to\breve F\)), so \(z\) comes from an integer of \(B\), which
equals \(b\) by injectivity of \(j\circ e\). Hence the valuation of \(\breve F\)
pulled back by \(T\) has the same integers as, and so is equivalent to, the
valuation of \(B\), and `isEmbedding_of_discreteValuation_comap` makes \(T\) a
topological embedding. Finally, \(T\) on the image of an integer \(x\) of \(F\) is
\(j\) of the image of \(x\) in \(E\) (\(e\) is \(F\)-linear), which the
compatibility of \(i\) and \(j\) and the base-integer clause of
`FrobeniusFixedExtension` identify with `completedBaseIntegerMap F x`.
