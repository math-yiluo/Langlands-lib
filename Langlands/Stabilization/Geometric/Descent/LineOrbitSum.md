# Rational orbit sums in the original unipotent coordinates

Arthur, *A stable trace formula II. Global descent formulas*, §1,
(1.4), pp. 11–16, and §2, (2.8), uses a sum over the local component
orbit divided by the order of the rational component group. This
module computes that inner expression in coordinates chosen before
normalizing the descendant. It uses the contragredient change of
coefficient coordinates for the expansion of *A stable trace formula I.
General expansions*, §§5 and 7.

Let \(R_b\) be the transport of the unipotent linear form with label
\(b\), and fix an ambient linear form \(V\). Put \(\lambda_b=z\)
when \(R_b=zV\) for a nonzero scalar, and zero when there is no such
scalar. The definition `lineScalar` chooses a witness if one exists.
Under `ConjugateLines` every \(R_b\) is nonzero, so the witness, when
present, is unique. Its support is finite even for an infinite basis.
For a rational point \(t\) in component \(i\) of the quotient \(Q\),
`lineOrbitSum` computes
\[
 \frac{1}{|Q_i^t(F)/Q_{i,t}(F)|}\sum_b \lambda_b f(b).
\]
The denominator uses the image of rational points in the component
group. The rational class indicator is applied separately in descent.
The sum vanishes if there is no match on the line and is independent
of the germ transport witness for fixed slice and bases.

Suppose the descendant basis has been rescaled by units \(s\)
preserving regular orbital measures so that conjugation permutes its
unipotent coordinates. If the new transport at \(a\) is \(zV\), then
the support of the original scalars is exactly the local component
orbit of \(a\) in the new basis. Indeed the normalized transports
are independent on distinct orbits. Proportional normalized
transports must coincide, and equality characterizes the orbit.
On this orbit \(\lambda_b=z/s_b\). The empty case and finiteness of
each component orbit give finiteness of support under the line
criterion. Summing in the original coordinates therefore gives \(z\)
times `normalizedRationalOrbit` for the new coefficients \(f(b)/s_b\).
`lineOrbitSum_coefficients` applies the calculation to both elliptic
coefficient families. This calculation alone makes no comparison
between the two families.
