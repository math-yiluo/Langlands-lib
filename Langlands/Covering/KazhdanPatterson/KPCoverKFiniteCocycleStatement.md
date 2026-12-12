# Intertwining cocycle for compact-finite Kazhdan–Patterson sections

`Langlands.KazhdanPatterson.KPCoverKFiniteIntertwiningCocycleStatement` states the
composition law for continued intertwining operators on the adelic Kazhdan–Patterson
cover \(E\) of \(\mathrm{GL}_r\) over a number field \(K\). The cover data, rational
splitting, local topology hypotheses, injective coefficient character \(\varepsilon\)
and covolume-one additive Haar measure are those of
[`KPCoverSmoothIntertwiningCocycleStatement`](KPCoverSmoothCocycleStatement.md).

For fixed data, `WeilHilbertSymbol.KPCoverKFiniteIntertwiningCocycle` uses
\(S(\omega)=\) `kpArchimedeanFiniteEisensteinSections` for the rational splitting of
this cover. By [`mem_kpArchimedeanFiniteEisensteinSections`](KPCoverBorelAutomorphy.md),
these are precisely the sections in \(\mathcal F_0(\omega)\) whose right translates by
the preimage of `kpArchimedeanCompact K r` span a finite-dimensional complex space.
The ambient functions still have type \(E\to\mathbb C\).

Take an Eisenstein character \(\omega\) with real exponent \(l\), permutations \(w,w'\),
the character \(\omega_1={}^w\omega\) conjugated by the rational lift of the permutation
matrix, and \(f\in S(\omega)\). Let \(M_1,M_2\) continue the intertwining integrals for
\(w,w'w\) on \(f\), respectively. They are meromorphic at each fixed group element with
holomorphy domains \(D_1,D_2\), and \(M_1(\nu)\in S(\omega_1)\) on \(D_1\). For **every**
\(h\in S(\omega_1)\), let \(M_Q(h,\cdot)\) similarly continue the integral for \(w'\) on
\(h\) with one holomorphy domain \(D_Q\) common to all these sections and group elements.
The conditions `IsKPIntertwiningContinuation` use agreement for sufficiently regular
real part after removing the flat twist at the transformed parameter.

For every \(\nu\in D_1\cap D_2\) with \(w\nu\in D_Q\), the assertion is
\[
 M_2(\nu)=M_Q(M_1(\nu),w\nu),\qquad (w\nu)_i=\nu_{w^{-1}(i)}.
\]
This is equality as functions on \(E\). There is no length-additivity condition on the
permutations and no separate genericity assumption on \(\nu\).

The formula follows the order of composition in Bernstein–Lapid, *On the meromorphic
continuation of Eisenstein series*, Theorem 2.3 (5), p. 191, and Kazhdan–Patterson,
*Metaplectic forms*, Theorem II.1.3, p. 111. This formulation uses the covered group
and section conventions of Kazhdan–Patterson §II.1 with the compact-finiteness
restriction of Bernstein–Lapid. It specifies arbitrary continuations on their common
domain, including an operator defined on the restricted conjugate section space.
It makes no assertion of existence of these continuations.
