# Recovering a common function from regular values

Let \(E=F(\sqrt d)\) with \(d\) nonsquare, and let \(T\) be its norm-one torus.
For a genuine function \(\phi\), a family of auxiliary functions \(A_\rho\)
indexed by continuous characters of \(E^\times\), and a function \(g\) on \(T\),
`RegularComparisonData` requires the equations

\[
  \phi(\operatorname{rootSection}(z))=g(z),\qquad
  A_\rho(y)=g(z)\rho(y) \quad (y/\bar y=z)
\]

only for \(z=a+b\sqrt d\) with \(b\ne0\). It places no continuity assumption
on the functions. In characteristic zero the section equation determines
all values over regular points by genuineness and the [lift sign](Genuine.md).
By [density](TorusExtension.md) there is at most one continuous \(g\) satisfying
these equations.

## From regular points to all points

`regularComparisonData_iff_of_continuous` assumes a proper nontrivially normed
field of characteristic zero, `LocalClasses d` and continuous inputs. Then the
equations are equivalent to equality with the genuine and auxiliary lifts of
\(g\) everywhere. The proof descends each input using `genuineEquiv` or
`auxiliaryLift_bijective`. The descended functions are continuous. For the
auxiliary input, lift a regular point by Hilbert 90 and cancel the nonzero
value of \(\rho\). Density on the ordinary torus suffices in both cases.

## Orbital interpretation

Suppose \(g\) satisfies the [ordinary regular transfer equation](Transfer.md),
\(L^2=\kappa(-1)\) and a continuous χ-datum exists. The theorem
`transfersComparisonFamily_iff_regularComparisonData` identifies this condition
on \(\phi,A\) with `TransfersComparisonFamily` for the given orbital measures.
It allows discontinuous inputs. The proof first transfers the canonical lifts of
\(g\). Comparing with the prescribed functions on the section and for a single
χ-datum at scale one proves necessity. Conversely the two equations on regular
fibres recover orbital transfer for every continuous χ-datum with its inverse
restriction and for every scale.

`transfersComparisonFamily_all_iff` makes the same reduction with all non-norm
representatives and compatible quotient measures, assuming ordinary transfer
for all of them. The forward implication uses `exists_nonNorm` and
`exists_regularMeasures`, so the quantification has a witness. This is a
regular-locus consequence of the elliptic example in Kaletha's *Lectures on
the Stable Trace Formula with Emphasis on SL₂*, Example 3.37, pp. 74–75,
and the comparison in *Covers of reductive groups and functoriality*,
Proposition 4.5.1 and Remark 4.5.2. The distinction between regular agreement
and full equality follows from the domains of the transfer equations.
