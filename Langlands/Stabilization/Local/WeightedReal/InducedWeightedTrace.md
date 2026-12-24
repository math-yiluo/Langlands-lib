# Twisted weighted trace on normalized induction at a regular parameter

`InducedWeightedTraceStatement` constructs the trace from regular pairs of
intertwining maps on the compact types of a normalized induction. This is
an intermediate result for the weighted character in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, V.1.2,
pp. 468–470. The operator prescription is from Waldspurger, *La formule
des traces locale tordue*, §2.7, with the passage to smooth tests in §5.4.

## Representation and test functions

Let \(P\) be a parabolic pair of a real reductive group \(G\), and let
\(\sigma\) on the zero Levi be admissible and unitary with finite length
Harish-Chandra module. Put \(\pi=\operatorname{Ind}_P^G(\sigma,\nu)\) with
the Library normalization and any complex split exponent. The assertion
`HasRegularWeightedTraces` is made for this Hilbert representation.
For a twisted space \(X\), a `TwistedAction` \(\tau\) on \(\pi\) with
character \(\chi\), and \(\delta\in X\), identify the twisted space with
\(G\) by \(g\mapsto g\delta\). Use the specified left Haar measure
\(d\mu(g)\) in this chart. For a compactly supported smooth test put
\[
 U(f)x=\int_G f(g)\pi(g)\tau(\delta)x\,d\mu(g).
\]
The topology is `testTopology` on `ManifoldTestFunction`. The action of
`TwistedInductionStatement` is one possible input under its compatibility
conditions.

## Intertwining data and regularity assumptions

For the maximal compact \(K\) the statement gives a semisimple decomposition
of the finite vectors, finite-dimensional blocks \(H_i\) and continuous
maps \(\ell_i\) extending the isotypic projections. For a root set and Levi
space \(a\), take maps \(J_{i,S}(\Lambda):H_i\to Y_{i,S}\) and reverse
maps \(J'_{i,S}(\Lambda)\) for each chamber \(S\). The base inducing
parameter is fixed and \(\Lambda\) measures displacement. Assume
`RegularWeight.RegularData` for each block, including invertibility at the
base, smoothness near it and the adjacent wall identities. Suppressing the
indices and writing \(D(\Lambda)=J'(\Lambda)J(\Lambda)\), the chamber
operator is
\[
 C(\Lambda)=D(0)D(\Lambda/2)^{-1}J(0)^{-1}J(\Lambda).
\]
The weight \(M_i\) is `RegularWeight.weight`, the limit of the sum over
chambers of \(\theta_S(\Lambda)^{-1}C_{i,S}(\Lambda)\) through the
common nonvanishing locus. The denominator uses the imaginary parameter
\(i\Lambda\) and the Gram volume as in `GMFamily.theta`.

`HasRayValues` requires, for each smooth vector \(x\), a regular direction
\(\xi\) and chamber vectors \(c_S(t)\) meromorphic at real \(t=0\), such
that for each \(i\) and all sufficiently small nonzero \(t\),
\(\ell_i c_S(t)=C_{i,S}(t\xi)\ell_i x\) for every chamber. The direction
may depend on the vector. Identifying the root data and verifying the
operator hypotheses for a specific system of standard intertwining
integrals are separate from this assertion.

## Trace and extension

The conclusion supplies continuous complex linear maps \(A\) and \(L\)
with values in bounded operators with the operator norm and in \(\mathbb C\),
respectively. The weighted operator satisfies the component equations
\(\ell_i A(f)x=M_i\ell_i U(f)x\). It is trace class, and writing \(\iota_i\)
for inclusion of the block into the Hilbert space, one has the convergent sum
\[
 L(f)=\operatorname{tr}(A(f))=
 \sum_i\operatorname{tr}_{H_i}(M_i\ell_i U(f)\iota_i).
\]
For left \(K\)-finite tests \(A(f)\) has finite rank. Every continuous
linear functional agreeing with \(L\) on these tests is equal to \(L\).
