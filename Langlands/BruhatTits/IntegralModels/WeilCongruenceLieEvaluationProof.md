# Evaluation of the congruence–Lie map in Weil pair coordinates

`WeilCongruence.congruenceLieEvaluation` proves
[`CongruenceLieEvaluationStatement`](WeilCongruenceLieEvaluationStatement.md).
Let \(A\) be a local principal ideal domain with maximal ideal \(\mathfrak m\)
and fraction field \(K\). Write \(M\) for the Weil congruence model defined by
an ideal \(J\subset C\) and a generic coefficient identification
\(e\colon K\otimes_A C\simeq B\). Suppose \(0<n\le m\le 2n\), \(b\in\mathfrak m^n\)
and \(X\) is an integral tangent with ideal coordinate \(j\). For a level-\(n\)
point whose generic coefficient is \(1+b\,e(1\otimes j)\), the actual
congruence–Lie homomorphism returns the class of \(b\cdot M.\mathrm{lieMap}(X)\).

Set \(S=A/\mathfrak m^m\) and \(I=\ker(S\to A/\mathfrak m^n)\). The depth
bound gives \(I^2=0\), and `congruenceIdealReduction` sends \(b\) to its class
\(\bar b\in I\). In any smooth affine model over a local domain,
`IntegralModel.congruenceLieHom_of_tangentPoint` evaluates the congruence–Lie
map when the reduced point is the integral tangent \(X\) evaluated at \(\bar b\).
The inverse kernel–tensor equivalence
`Lie.SquareZero.kernelTensorAddEquiv_symm_tmul` identifies that point with
\(\bar b\otimes X\). Then `IntegralModel.congruenceLieTensorEquiv_tmul` gives
the class of \(b\cdot M.\mathrm{lieMap}(X)\) in the existing Lie-lattice quotient.

For a finite projective coefficient algebra \(D\), `WeilGm.affineUnitsEquiv_tangentPoint`
computes the value of an integral tangent with coordinate \(d\in D\) at an element
\(i\) of a square-zero ideal in a test algebra \(S\). Over the dual numbers,
`WeilGm.dualUnitsEquiv_lieCoefficientEquiv` identifies the tangent unit with
\(1+\epsilon d\). Naturality of the affine unit equivalence transports this unit
along the coefficient map taking \(\epsilon\) to \(i\), giving
\(1+d\otimes i\) in \(D\otimes_A S\).

For the entry theorem, take \(D=A\times_{C/J} C\). The included tangent has
coordinate \(d=(0,j)\) by the first-projection kernel condition and the
construction of `WeilCongruence.lieIdealEquiv`. The congruence subgroup
equivalence lifts the given point to an integral section. Its included unit
in \(D\) has first coordinate \(1\). Naturality along `WeilCongruence.toAmbient`
expresses the generic coefficient as \(e(1\otimes c)\), with \(c\) the second
coordinate. Since \(C\) is free over \(A\), the map \(c\mapsto1\otimes c\) into
\(K\otimes_A C\) is injective. The assumed generic coefficient therefore gives
\(c=1+bj\). The section unit in \(D\) is \(1+bd\).

`IntegralModel.congruenceAffinePointsEquiv_reductionAt` presents reduction
as coefficient change on the section. Under the affine unit equivalence the
included reduced point has coefficient
\((1+bd)\otimes 1=1+d\otimes\bar b\) in \(D\otimes_A S\). This calculation
uses scalar extension of the pair algebra, so the ideal coordinate \(j\) is
carried in the \(J\)-summand of \(D\simeq A\oplus J\) as an \(A\)-module.
Naturality of tangent evaluation along the kernel inclusion gives the same
coefficient for \(X\) evaluated at \(\bar b\). The affine equivalence and the
kernel monomorphism give equality of the reduced points, so the smooth-model
formula applies.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Proposition
A.5.19(3) and Remark A.5.20, printed pp. 642–643 (PDF pp. 673–674), construct
and describe the square-zero congruence–Lie map. Example A.5.21, printed
pp. 643–644 (PDF pp. 674–675), gives the multiplicative formula \(x\mapsto x-1\).
The proof above implements that calculation in the Weil restriction of the
pair algebra. Proposition B.10.16, printed pp. 694–695 (PDF pp. 725–726),
uses this type of calculation in the induced case to compare its map with
the map of Proposition B.6.9, printed pp. 673–674 (PDF pp. 704–705).

- Literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`
- SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`
