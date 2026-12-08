# Finite change of compact for covering parameter twists

`CoverEisensteinFiniteCompactCutoffsStatement` concerns maximal compacts \(K\) and \(L\) with the same infinite projection and Iwasawa coverage for the source parabolic. For each covering automorphic inducing function \(\phi\), a fixed finite family of covering automorphic functions \(\phi_v\) gives the twist identity

\[
 \phi(e)m_K(\pi e)^\lambda
 = \sum_v e^{\langle\lambda,v\rangle}\phi_v(e)m_L(\pi e)^\lambda .
\]

The index \(v\) ranges over values of the difference of the two Iwasawa heights. This difference has finite range and depends only on the finite adelic coordinates. The cutoffs restrict \(\phi\) to its clopen fibers. The fibers are stable under the lifted inducing subgroup on the left and under a common open finite level on the right.

The proof `coverEisensteinFiniteCompactCutoffs` uses the linear height decomposition and applies it at \(\pi e\). On a lifted archimedean slice the cutoff is constant, so a slice of a cutoff function agrees locally with a slice of \(\phi\) or zero. Germ locality preserves the center equations. Right infinite translations commute with the cutoff, so the compact translates still span a finite-dimensional space. The cutoff also preserves continuity and the moderate growth bound. These are the inducing functions for the finite compact comparison in the difference equation of Bernstein–Lapid, §8.5.
