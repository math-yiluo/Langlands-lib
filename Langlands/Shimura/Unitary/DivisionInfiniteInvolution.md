# Clozel's involution on the full infinite factor

`divisionInfiniteInvolution` acts on the actual archimedean points of the
unit group of the Harris division algebra. It extends the second-kind
involution with CM conjugation on the infinite adele ring and takes the
inverse on units. `divisionAdelicInvolution_ofInfinite` identifies it
with the restriction of Clozel's full adelic involution along the
infinite-factor inclusion. The proof uses naturality for the two
projections of the adele ring to the infinite and finite adele rings.

For any matrix chart `s` over the infinite adele ring,
`exists_divisionInfiniteMatrixChart_involution` gives a fixed unit `U`
such that the involution in the chart is conjugate inverse transpose
followed by conjugation by `U`. In the chart, the scalar-extended
involution and the entrywise conjugate transpose are anti-automorphisms
with the same scalar action. Comparing them gives an algebra automorphism
over the infinite adele ring. Its action is inner by
`exists_unit_conj_of_algEquiv_pi`, since that ring is a product of the
archimedean completion fields. Taking inverses on units gives the
formula.

The map uses the involution in Clozel (1991), §3.1, Corollary 3.4,
printed p. 108. Source `clozel-1991-selfdual-galois`,
SHA-256 `9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`.
[Clozel (1991), Corollary 3.4](https://www.numdam.org/item/PMIHES_1991__73__97_0/)
