# The kernel of the translation action on torus cosets

The local count for the one-dimensional case of Halleck-Dubé,
Lemma 16.21, pp. 159–160, requires separating representatives after
quotienting by rational translations. This module derives the
integrality test for those translations in `PairTorusTranslations`.

For the Levi model and an arbitrary element \(g\) over the inertia
fixed field, `chartSubgroup g` consists of the rational points \(y\)
such that \(g y g^{-1}\) is integral over that field. This group is
compact. Indeed, choose a finite unramified stage carrying \(g\). The
tower identities for integrality identify the subgroup with the inverse
image of the compact group of integral points at that stage. Extension
of rational points is a closed embedding by `RegularSlice.closed_extend`
and `TorusFixedPoints.closed_embedding`, and conjugation preserves this
property.

Take \(g\) to be the change of coordinates of any rational class in
`PairPositions`. Pull the compact subgroup back along the closed
embedding of the stabilizer torus. All rational characters have order
zero on this compact subgroup. The converse is `chart_unit`, which
uses regular diagonalization. Thus `chart_unit_iff` identifies the
inverse image on the torus with the common norm kernel. The section of
character orders recovers its parameter after applying the order map,
so `translation_integral_iff` gives
\[
   \operatorname{translation}(\ell)\in K \quad\Longleftrightarrow\quad
   \ell=1
\]
in multiplicative notation, with \(K\) the integral Levi subgroup in
the diagonalizing coordinates.
