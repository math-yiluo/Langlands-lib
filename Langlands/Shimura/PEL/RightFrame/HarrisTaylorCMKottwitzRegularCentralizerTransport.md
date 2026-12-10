# Transport of a regular rational similitude centralizer

`RegularRationalCentralizerTransportStatement D` asserts that in the division
case, two geometrically conjugate rational similitudes admit an involution-
preserving centralizer transport if the source is regular. The proof uses
`exists_conj_commute_of_isGeometricallyConjugate` to obtain a rational algebra
unit conjugating the two points. The resulting Gram unit lies in the source
centralizer algebra. Regularity makes that algebra commutative by
`commute_of_commute_regular`, so the Hermitian twist by the Gram unit acts as
the original involution on it.

`RegularCentralizerTransport.pointsContinuousEquiv_unit_eq_conj` compares this
transport after scalar extension with another conjugator over the extension
ring. It identifies the underlying unit of the transported centralizer point
with conjugation by the second unit. The proof first commutes the rational
conjugation with scalar extension on tensors. The ratio of the two conjugators
commutes with the extended source entry and hence with the centralizer point,
by `commute_of_commute_extendUnit`.
