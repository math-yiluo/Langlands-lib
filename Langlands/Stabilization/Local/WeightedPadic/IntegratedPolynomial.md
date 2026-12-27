# Polynomial integrated actions and smooth weighted traces

This is a sufficient criterion for the uniform finite compression in
`WeightedCharacterStatement` and the smoothness and Fourier inversion
used for weighted characters in Waldspurger, *La formule des traces locale
tordue*, arXiv:1205.1100v2, §§2.7 and 6.4, pp. 39 and 133–135.

Take `InducedAction` on a complex vector space \(V\) for a totally
disconnected locally compact Hausdorff group with its Borel structure and
left Haar measure \(dg\). The parameter \(z\) runs through `RealTorus Λ` for
a full lattice \(\Lambda\). Write \(\chi_y(z)\) for `phase y z` and
\(P_z(d)=\rho_z(d)A_z\) for the twisted action, in that order.
`CompactPolynomial` means that on each compact set \(C\) there is a finite
set \(A\subset\Lambda\) such that for each \(d\in C\)
\[
 P_z(d)=\sum_{y\in A}\chi_y(z)T_y(d)
\]
for some algebraic endomorphisms \(T_y(d)\), simultaneously for all \(z\).
This is motivated by the compact picture, in which the parameter occurs
through the heights of Levi factors in Iwasawa decompositions.

`IntegratedPolynomialStatement` asserts that the integrated twisted
operators \(P_z(f)=\rho_z(f)A_z\) are also trigonometric polynomials in
\(z\) with a finite frequency set depending only on a compact set
containing the support of the test. The coefficients can be taken in
`finiteRankEnd V`. In particular integration introduces no need for a
topology on \(V\). To see why, on the span of the finitely many phases,
point evaluations span the dual since their joint annihilator is zero.
Choose linear coefficient functionals reconstructing each polynomial and
write them as finite linear combinations of evaluations. The corresponding
linear combinations of the integrated operators have finite rank. Applying
the reconstruction identity on vectors before integration yields the
claimed operator polynomial.

The remaining conclusions concern finite `WeightBlock`s. The
`CoversFinite` hypothesis asks for a block containing each given
finite-dimensional subspace of \(V\). For a fixed test, one can therefore
put the sum of the coefficient ranges in a single block \(j:H\to V\).
Factoring each coefficient through \(j\) gives \(P_z(f)=jU_z\) with
\(U_zj\) polynomial, hence continuous. This gives `InducedAction.Factors`
without assuming a common block for all compact tests.

Suppose also that \(W_z\) restricts to the specified block weights
(`HasBlockWeights`) and all block denominators are nonzero on the torus.
On the selected block the weighted trace of §2.7 is the finite trace of
the block weight times \(U_zj\), by cyclicity. Multiplying two finite
phase sums adds their frequencies. Consequently the statement gives a
finitely supported scalar numerator \(N\) with
\[
 J(z)=\operatorname{tr}(P_z(f) W_z)
     =\operatorname{den}_H(z)^{-1}\sum_y\chi_y(z)N(y).
\]
It gives `Schwartz.TorusSmooth J`, smoothness on lifting to any finite
family of directions on the real dual. For additive probability Haar
measure on the torus it also gives rapid decay of
\(c_y=\int J(z)\chi_{-y}(z)\,d\sigma(z)\), absolute summability of the
positive-phase series and its equality to \(J\) everywhere, as in
`Schwartz.FourierSeriesStatement`. This criterion leaves the construction
of the blocks and the absence of poles as separate hypotheses.
