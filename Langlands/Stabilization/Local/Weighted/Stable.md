# The stable weighted row

Mœglin–Waldspurger, vol. 1, II.1.10(8), pp. 217–218, defines the row by
subtracting smaller stable rows evaluated on transfers. `StableInputs`
specifies the local data at one step of this induction. The source and
Levi charts have stable rows and compatible measures. `LocalTriplet.Inner`
requires a quasi-split group, an inner twist and trivial class. The dual
Levi has trivial pinned twist.

## Parameters

`WeilAt` uses the local Weil group in the algebraic closure chosen for
the pinned triplet. In the matrix model, `parameterCenter` intersects
the center fixed by the Weil group with the centralizer of the twist.
`DualLeviPlacement` expresses inclusion of the Levi L-group in common
matrix coordinates. In these coordinates write \(Z_M,Z_G\) for the
two fixed centers.

`CentralParameters` takes as input the attachment of an ambient datum to
each \(z\in Z_M\), with element \(\tilde\zeta z\) and the prescribed
ambient central cocycle. This is where the endoscopic construction of
I.3.3 enters. The list `rep` contains elliptic parameters with nonzero
center index. Every elliptic parameter in scope has a unique representative
modulo \(Z_G\), as expressed by `covers`. Nonelliptic terms have coefficient
zero. For II.1.10 the element \(\tilde\zeta\) is one, the cocycle is trivial,
and `nonidentity` excludes the unit coset. For II.1.12 that coset stays
in the indexing rule.

`MatchedTarget` supplies the auxiliary target, matching rows, and a transfer
map satisfying the row equations at the indexed datum. The identification
of the algebraic groups with their matrix dual models, the construction of
the attachment, and the realization of these particular matching data for
that attachment are inputs from endoscopy. The record checks the stated
matrix and test equations, without deriving those identifications.

## The subtraction

The inputs for each system \(B\) are the invariant recursion data of
`LocalRows` and the smaller stable integrals with the transported weights.
`SmallerTarget` compares Lie dimensions of derived subgroups before any
auxiliary extension. For a stable geometric distribution \(\delta\),
`StableInputs.integral` computes

\[
 I_M^{\tilde G}(\delta,B,f)-
 \sum_{s\ne 1} [Z(\widehat{G'(s)})^\Gamma:Z(\widehat G)^\Gamma]^{-1}
 S^{G'(s)}_M(\delta,B,f^{G'(s)}).
\]

Here the sum is over the effective representatives and the index is
`matrixCenterIndex` in the chosen realization. The lower rows act on
the stable geometric submodule. Linear extensions allow `stableWeighted`
to operate on ambient duals. Only values on the original submodule occur
in the stability test.
