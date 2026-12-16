# Integral realization of a pair of conjugators

`MarkedFrameRealizationStatement` is the existence direction of the description by frames of one regular virtual isogeny class. It uses the source level of the Hecke correspondence, the regular away support hypotheses of `fixedPointRegularIndex`, and the prime-local test with the specified hyperspecial level.

Fix a regular index $i$, a virtual datum $Z_0$, an away comparison and a crystalline comparison with the away and twisted entries of the chosen representative of $i$. The crystalline realization is `fixedPointDieudonne v`, the primitive source with its chosen coherent dual. Given any admissible pair $x$ in `TripleConjugators`, there is a point $z$ in `fixedPointIsogenyClass` for $i$ and $Z_0$ with a `MarkedFrame` for $x$.

Thus one rational isomorphism to $Z_0$ intertwines the action and Frobenius, preserves the polarization up to a rational unit, and simultaneously gives the two prescribed coordinates. The away coordinate is recorded by equality of source level orbits with the inverse coordinate acting on the right. The crystalline coordinate is recorded by testing integrality on the whole Dieudonné module after undoing the coefficient embedding shift via `markingBack` and `markingShift`. These are the equations of `HarrisKottwitzIntegralFrameRealization`.

This is a specialization of the realization argument in Kottwitz, *Points on Some Shimura Varieties over Finite Fields* (1992), §16, pp. 429–434, to the Harris regular fibre and the Library's comparison conventions. The statement concerns existence for each pair. It leaves the identification of pairs yielding the same point and the count of orbits separate.
