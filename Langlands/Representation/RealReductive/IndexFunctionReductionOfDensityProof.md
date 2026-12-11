# Proof of the index-function reduction from the index density

The theorem `indexFunctionReductionOfDensity` uses the index-function existence
statement to choose \(f\) with the required support and trace. The index measure
has the same trace by `IndexMeasureTraceStatement`. The continuity, conjugacy
invariance and \(K\)-finiteness of its density then give the hypotheses of
`RegularizedMeasureOrbitalStatement`. That statement gives the vanishing at
nonelliptic regular elements and a determinant formula at elliptic regular
elements.

The proof complexifies the real endomorphism \(1-\operatorname{Ad}(k)P\), where
\(P\) projects onto \(\mathfrak p\) along \(\mathfrak k\). The Cartan involution is
the identity on the zero grading space and acts by \(-1\) on the other two
eigenspaces. In the grading decomposition the complexified endomorphism
therefore has blocks \(1\), \(1-\operatorname{Ad}(k)|_{\mathfrak p^+}\) and
\(1-\operatorname{Ad}(k)|_{\mathfrak p^-}\). Invariance of the complex trace form
makes grading spaces orthogonal whenever their eigenvalues have nonzero sum.
Its nondegeneracy then gives a perfect pairing between \(\mathfrak p^+\) and
\(\mathfrak p^-\). The pairing identifies \(\operatorname{Ad}(k)\) on the plus
space with the dual of \(\operatorname{Ad}(k^{-1})\) on the minus space. Their
determinants after subtraction from the identity agree.

For elliptic regular \(k\), a fixed vector \(X\) in \(\mathfrak p\) yields the
one-parameter subgroup \(\exp(tX)\) in the compact centralizer. Its
\(\mathfrak p\)-coordinates under the Cartan homeomorphism are \(tX\). These
coordinates have bounded norm by compactness, so \(X=0\). Since the adjoint
action of \(k\) preserves \(\mathfrak p\), a kernel vector of
\(1-\operatorname{Ad}(k)P\) would be such a fixed vector. Its determinant is thus
nonzero, so the plus-space determinant can be canceled against the factor
in the density formula. This gives the claimed minus-space determinant times
the orbital integral with its centralizer mass.

The use of the trace identity follows Labesse, *Pseudo-coefficients très
cuspidaux et K-théorie* (1991), §2 and Proposition 5, printed pp. 609 and 611.
The determinant cancellation specializes Clozel–Labesse, *Orbital integrals
and distributions* (2011), Theorem 2.2 and Proposition 3.3, printed pp. 109 and
111–112.
