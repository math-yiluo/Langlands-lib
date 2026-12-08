# Whittaker multiplicity one for the Shahidi induced representations

`Langlands.PadicField.TopologicalData.shahidiInducedWhittakerMultiplicityOne`
proves that any nonzero standard Whittaker functional spans the space of
standard Whittaker functionals on the source or target of the Shahidi
intertwiner, at every complex parameter.

The proof first identifies the supplied p-adic topology and valuative relation
with the canonical realization. The valuation comparison \(x \leq_v y\) for
\(y \ne 0\) is equivalent to \(x/y\) belonging to the valuation ring, which
is the closed unit ball for the canonical norm. For \(y=0\) the comparison is
equivalent to \(x=0\).

`RankinSelberg.isOfWhittakerType_of_isGeneric` gives full Whittaker type for
each inducing representation. The determinant-power twists have open kernel
and restrict trivially to the upper unipotent, so
`RankinSelberg.isOfWhittakerType_twist_iff` preserves this type. Applying
`RankinSelberg.normalizedProductWhittakerType` to the ordered pair at \(s\)
and to the reversed pair at \(-s\) gives a linear equivalence of each
functional space with \(\mathbb C\). If \(e\) is this equivalence and \(u\)
is a nonzero functional, any functional \(u'\) equals
\((e(u')/e(u))u\), by injectivity of \(e\).

The uniqueness used by Shahidi to obtain the scalar in (0.3) is discussed
on printed pages 68 and 72 of *Fourier transforms of intertwining operators
and Plancherel measures for GL(n)* (1984), registered as
`shahidi-1984-fourier`, SHA256
`a10d5c605d94d4e85d0e5f453d6a8c233d91e3cb60d538f430d8ad900cbb6b29`.
The normalized heredity theorem used here derives from the comparison of
Whittaker spaces under parabolic induction in Rodier's *Modèles de Whittaker
des représentations admissibles des groupes réductifs p-adiques quasi-déployés*,
Chapter V.2, Theorem 4, PDF page 36 of the modified author manuscript,
registered as `rodier-whittaker-author-manuscript`, SHA256
`8c110b6b626108ec67421f288baa4b761a8073df2c68db6be8360b654f569812`.
