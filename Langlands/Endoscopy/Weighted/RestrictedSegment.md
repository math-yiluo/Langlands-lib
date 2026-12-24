# Global values of a local segment

Halleck-Dubé, Definition 16.9 and Remark 16.10 (p. 153), place the local
contribution in the global space of weights. This calculation applies
that operation to the two-endpoint situation of Lemma 16.22 (pp. 163–164).
It takes a `ChamberRestriction` between two full Levi rows, with projection
$\pi$, and a nonnegative degree factor $d$.

For local segment direction $x$ and parameter $t$, `segmentData` transports
positivity, the endpoint formula, and integrability of the density and the
first moment. The latter follows by multiplication by $d$. The resulting
`segmentBlock` retains the local measures and uses the restricted heights.
`segmentBlock_value` gives its face integrals. The bottom retains the mass.
A relative line containing $\pi x$ gives
$$d\,\operatorname{moment}(t)\,\lVert\pi x\rVert.$$
All other faces have value zero. This uses the transferred first moment and
`LeviBlock.value_of_segment` after descent from `SegmentData`.

When a nonzero $x$ belongs to a local relative line, `exists_segment`
recovers the two integrability conditions from the local Levi block. Given
a local segment value $z$ that already incorporates the local length, the
new segment value is $d(z/\lVert x\rVert)\lVert\pi x\rVert$. The argument
cancels only the nonzero local length. `exists_constant` treats constant
heights with the same mass by using zero segment parameters. Both existence
statements identify the underlying height block with the prescribed one.
