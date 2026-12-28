# Descent of smooth weighted operators and their traces

`ContinuedDescentStatement` gives an operator version of the compact-type
calculation for descent in Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. I, V.1.2, p. 471. It derives summability
and continuity of the face traces from common meromorphic data.
Identification of a face with a normalized constant term requires a
compatible parabolic model as in `RefinementTrace`.

Consider an admissible Hilbert representation \(\pi\) of a real reductive
\(G\) satisfying `HasKTypeMultiplicityBound` for some constant. Use a
fixed twisted action \(\tau\), twisted point \(\delta\) and Haar measure
\(\mu\). On smooth compactly supported tests in the chart of \(\delta\) put
\[
 U(f)v=\int_G f(g)\pi(g)\tau(\delta)v\,d\mu(g).
\]
There are isotypic blocks \(H_i\) for the maximal compact subgroup, with
inclusions \(j_i\) and continuous extensions \(\ell_i\) of the algebraic
projections, such that every trace-class operator \(T\) has the unordered
trace expansion \(\operatorname{tr} T=\sum_i\operatorname{tr}(\ell_i Tj_i)\).
The same choices work throughout the following assertion.

Use the hypotheses of `ContinuedTrace` on a fine Levi space \(a\) for
\(\Phi\). Take correcting roots \(A_0\subseteq\Phi\) nonzero on \(a\),
opposite pairs of factors on these roots, and unitary chamber maps
\(N_{i,S}\) with analytic vector orbits and rank-one transitions. At the
base point \(x\in a^*\) in imaginary-axis coordinates assume
`IsMeromorphicShift` on every smooth vector, with fixed coordinate maps,
return operators and exceptional divisors. Thus the block projections of
the returned chamber vectors agree off the divisors near zero with
\(N_{i,S}(x)^{-1}N_{i,S}(x+\Lambda)\) applied to the projected vector.

Let \(b\le a\) be a Levi space. Take unitary maps \(M_{i,Q}\) for the
coarse chambers, identified whenever \(Q\subseteq S\) with
\(N_{i,S}(x+\operatorname{extendParam}_{b,a}\Lambda)\) by a fixed target
isometry for this triple \(i,Q,S\). Use a generic offset in
\(a\cap b^\perp\) and the section \(q_L\) and measure factors \(d_L\)
of `FaceDescent` with central space \(\operatorname{centralSpace}(\Phi)\).
For each \(L\in\operatorname{leviSpaces}(\Phi,a)\) let \(V_{L,i}\) be
`leviBlockWeight` at \(q_L\), with only the correcting roots in
\(\Phi_{q_L}\) and maps indexed by \(q_L\cup S\). Let \(W_i\) be the
continued weight for \(M_i\) at zero, retaining roots nonzero on \(b\)
and translating both factors by the fine parameter as in `BlockDescent`.

There are continuous linear maps \(A_L\) to bounded operators and
\(J_L\) to scalars. For all tests \(f\) and vectors \(v\), \(A_L(f)v\)
is a weight value in the sense of `IsWeightValue` for the restricted
canonical blocks at \(U(f)v\). In particular,
\(\ell_i A_L(f)=V_{L,i}\ell_i U(f)\). There are meromorphic chamber
values on a regular ray, and for every such realization on any regular
ray the vector sum continues analytically to this value at zero. Each
\(A_L(f)\) is trace class and
\[
 J_L(f)=\operatorname{tr}A_L(f)=
 \sum_i\operatorname{tr}(V_{L,i}\ell_i U(f)j_i).
\]
Then \(T=\sum_L d_L A_L\) and \(J'=\sum_L d_L J_L\) are continuous,
\(T(f)\) is trace class and is the unique bounded operator satisfying
\(\ell_i T(f)=W_i\ell_i U(f)\) for all \(i\), and
\[
 J'(f)=\operatorname{tr} T(f)=\sum_i\operatorname{tr}(W_i\ell_i U(f)j_i).
\]
The type sums are unordered. The coarse conclusion concerns the block
values at zero. It requires no restriction of the meromorphic vector
families to a possibly singular coarse parameter subspace.
