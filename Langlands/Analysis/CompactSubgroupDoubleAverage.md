# Two-sided averaging over a compact subgroup

For a real-valued function \(f\) on a second-countable topological
group \(G\), a compact subgroup \(K\), and a finite measure \(\nu\) on \(K\),
`compactSubgroupDoubleAverage` is
\[
Af(x)=\int_{K\times K}f(kxl)\,d(\nu\otimes\nu)(k,l).
\]
The group and subgroup carry their Borel σ-algebras. If \(G\) is locally
compact and \(f\) is continuous, the average is continuous by continuity
of integration over the compact parameter space. If \(f\) has compact
support, \(Af\) vanishes outside
\(K\,\operatorname{tsupport}(f)\,K\), a compact set. Right invariance of
\(\nu\) gives left \(K\)-invariance of \(Af\). Left invariance of \(\nu\)
gives right \(K\)-invariance of \(Af\).

Suppose \(\mu\) is a left and right invariant, σ-finite measure on \(G\)
that is finite on compact sets, and \(\nu\) is invariant under inversion.
For a continuous compactly supported test \(\eta\) and a continuous
real-valued \(f\), the file proves
\[
\int_G A\eta(x) f(x)\,d\mu(x)=\int_G \eta(x) Af(x)\,d\mu(x).
\]
The two joint integrands are continuous with compact support on
\(G\times K\times K\). Fubini, left and right translation of \(\mu\), and
inversion of both compact variables prove the identity.

The average provides an unweighted majorant for the two-sided weighted
coefficient integral obtained from compact reproduction. The corresponding
two-sided reproduction identity appears in Cowling, Haagerup and Howe,
*Almost L² matrix coefficients* (1988), Theorem 2, printed p. 105.
