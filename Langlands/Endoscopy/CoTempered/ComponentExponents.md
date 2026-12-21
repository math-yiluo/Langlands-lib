# Jacquet exponents at connected cuts of arbitrary type

`ClassicalLevi.CutData.Opposed` is the geometric comparison used here for
the exponent implication of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Lemma 7.2.3 p. 125 and Appendix C.1–C.2 pp. 165–168
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The two calculations extend `RationalCasselmanProof` and
`RationalExponentReflectionProof` to individual cuts, including nonmaximal
connected intersections.

## Contracting direction

For a normalized-exponent tempered representation in a rational chart,
`exists_exponent_of_scalar` applies `temperedSubquotientScalar` to an actual
nonzero subquotient of the normalized Jacquet module. If the contracting
cocharacter at a uniformizer $x$ acts by a scalar of norm $|x|_F^b$, the
valuation formula for the normalized real part gives evaluation $b$ on the
cocharacter. Every restricted root in the parabolic presentation evaluates
positively there by the radical identity, so the cone condition gives
$b\ge 0$. In `exists_exponent_of_occursTwist`, transport to the point image
preserves the irreducible tensor subquotient. The scalar identity in the
chart and `detTwistScalar` give $b=[E:F]ks$ for the twist of exponent $s$.
Both the degree and the GL size are positive, hence $s\ge 0$.

## Opposition

For charts $A,B$ with the same ambient rational realization, `Opposed`
requires the standard type of $B$ to equal the opposite of that of $A$ and
the GL sizes to agree. `blocks` transports the product coordinates along
these equalities. There must be a longest lift whose inverse transport on
the GL subgroup is inverse transpose up to inner conjugation, and the target
must satisfy `AubertLevi.StandardBlocks` for its inner parabolics. The two
charts may thus be on different flags. No assertion that opposition fixes a
particular terminal node enters the definition.

`reflect` starts with a rational Aubert pair and an actual occurrence at
$A$. It passes to the standard Levi, where `jacquet_class` gives the signed
class equality and `levi_detect_term` finds a contributing inner
induction–Jacquet term on an irreducible subquotient of the target Jacquet
module. `transported_first` detects the transported GL factor in that term.
`glReflection` for the identity field automorphism gives a supercuspidal
factor with unitary base twisted by $-s$. The target block condition lets
`recover_product` find this factor in an irreducible tensor constituent of
the target Jacquet module. Transport back through $B$ gives the asserted
occurrence. This argument does not prescribe the new residual representation.
