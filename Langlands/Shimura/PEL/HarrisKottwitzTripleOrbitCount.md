# The two orbital integrals for a single correspondence

For a triple with `RegularTripleOrbitalData`, `levelOrbits U g` is the
double quotient of supported pairs of conjugators. The rational centralizer
acts on the left. The inverse opposite of the tame level and the extension
level act on the right. The support condition uses `awayDoubleCosetTest D U g`
and the test `complexHeckeFunction T.phi` under twisted conjugation.

Assume this set is finite, the tame level is sufficiently small and both
levels have Haar mass one. `card_levelOrbits` identifies its cardinality
with the product of the finite covolume and the two orbital integrals.
This is `card_finiteOrbitDiagonal` for the given orbital measures. The
away double coset has representative `g.unop⁻¹`, and the extension double
coset has representative `T.representative`. Continuity of the twist and
`twist_mem_level_iff` allow the second test to descend to the extension
level. `diagonal_free` proves the required freeness from tame smallness.

`term_eq_card_levelOrbits` reinserts the relative Hasse multiplicity and
the value of the character on the rational component. It does not identify
the geometric fibre or prove finiteness of the supported orbits.
