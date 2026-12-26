# Proof of the regular weighted trace formula on normalized induction

`inducedWeightedTrace` proves `InducedWeightedTraceStatement`. The proof
has two parts. The private theorem `regularTraces` proves
`HasRegularWeightedTraces` for any Hilbert representation \(\pi\) of \(G\)
whose action is admissible for the maximal compact subgroup \(K\)
(`IsAdmissibleLC`) and that has a compact type multiplicity bound
(`HasKTypeMultiplicityBound R π C` for some real \(C\)). Then
`inducedWeightedTrace` takes a parabolic pair \(P\), unitary admissible
finite length data \(\sigma\) on the zero Levi and an exponent \(\nu\).
`inducedMultiplicity` gives a natural number \(n\) such that, for every
\(\nu\), the normalized induction \(\operatorname{Ind}_P^G(\sigma,\nu)\) is
admissible for \(K\) and has multiplicity bound \(n\). So `regularTraces`
applies to it.

The proof of `regularTraces` follows the order of the conclusion of
`HasRegularWeightedTraces`.

## Compact projections

Let \(F\) be the space of \(K\)-finite vectors of \(\pi\) and \(\rho\) the
action of \(K\) on it. Applied to \(\pi\) and its admissibility,
`kTypeTrace` gives the following:

* the semisimplicity of \(F\) as a module over the group algebra
  \(\mathbb C[K]\);
* the family of block projections `KFiniteDual.proj` indexed by
  `KFiniteDual.Block ρ`. By `IsBlockFamily` these are pairwise orthogonal
  idempotents on \(F\) that commute with \(K\), have finite-dimensional
  ranges \(H_i\), preserve every \(K\)-stable subspace, and for each vector
  sum to the identity with finitely many nonzero terms;
* continuous linear maps \(\ell_i\colon\pi.\mathrm{Space}\to H_i\) that agree
  with the projections on \(F\);
* the trace expansion: for every trace class operator \(U\),
  \[
    \operatorname{tr}U=\sum_i\operatorname{tr}_{H_i}(\ell_iU\iota_i),
  \]
  as a `HasSum`, where \(\iota_i\) is the inclusion of \(H_i\).

The first three items are the witnesses of the first three existentials of
`HasRegularWeightedTraces`. The trace expansion is used for the closed
weight below.

## The block weights

Fix a root set \(\Phi\), a Levi space \(a\) and, for each block, maps
\(J_{i,S}\), \(J'_{i,S}\) satisfying `RegularWeight.RegularData`. Let
\(C_{i,S}\) be `RegularWeight.chamber` and \(M_i\) be
`RegularWeight.weight` on \(H_i\). The fourth clause of `regularWeight`
says that the weighted chamber sum
\(\sum_S\theta_S(\Lambda)^{-1}C_{i,S}(\Lambda)\) tends to \(M_i\) in
operator norm as \(\Lambda\to0\) through the common nonvanishing locus
`regular Φ a`. The private lemma `regularLimit` extracts this limit.

## The closed weight

Applied to the projections, the maps \(\ell_i\), the trace expansion and
the block weights \(M_i\), `closedBlockWeight` gives a subspace \(D\)
containing \(F\) and a linear map \(W\colon D\to\pi.\mathrm{Space}\) with
these properties:

* the graph of \(W\) is closed in the product of two copies of the Hilbert
  space (`IsClosedWeight`);
* for all vectors \(x,y\),
  \[
    x\in D\text{ and }Wx=y\quad\Longleftrightarrow\quad
    \ell_iy=M_i\ell_ix\ \text{for every }i;
  \]
* for bounded \(U\) and trace class \(A\) with \(Ax=W(Ux)\) for every
  \(x\) (including \(Ux\in D\)),
  \[
    \operatorname{tr}A=\sum_i\operatorname{tr}_{H_i}(M_i\,\ell_iU\iota_i),
  \]
  again as a `HasSum`.

To see that \(D\) contains the smooth vectors, take a smooth vector \(x\).
`HasRayValues` gives a regular direction \(\xi\) and chamber vectors
\(c_S(t)\), meromorphic at \(t=0\), with
\(\ell_ic_S(t)=C_{i,S}(t\xi)\ell_ix\) for all small \(t\neq0\). Applied to
the graph equivalence and the block limits, `rayWeight` gives
\(x\in D\): the chamber sum on the line has a removable singularity at
\(0\), and its value there is \(Wx\).

## The trace class test action

The twisted action \(\tau\) packaged as an \(\omega\)-representation
(`TwistedAction.toOmega`) has \(\pi\) as its ordinary representation and
\(\tau\) as its twisted operators. Its integrated test operators are
\[
  U(f)x=\int_G f(g)\,\pi(g)\tau(\delta)x\,d\mu(g).
\]
`smoothWeightedTrace` takes the admissibility, the multiplicity bound and the
closed weight \(W\), whose domain contains \(F\) and the smooth vectors.
It gives continuous linear maps \(A\) and \(L\) on the smooth compactly
supported tests with these properties:

* \(U(f)x\in D\) and \(A(f)x=W(U(f)x)\) for all \(f\) and \(x\);
* \(A(f)\) is trace class with \(L(f)=\operatorname{tr}A(f)\);
* for every left \(K\)-finite test \(f\), `HasFiniteWeightedTrace` holds
  for the restriction of \(W\) to \(F\), the operator \(U(f)\) and the value
  \(L(f)\): \(U(f)\) maps into \(F\), and there is a finite rank trace class
  operator \(Q\) with \(Qx=W(U(f)x)\) for every \(x\) and
  \(\operatorname{tr}Q=L(f)\);
* every continuous linear functional that agrees with \(L\) on the left
  \(K\)-finite tests is equal to \(L\).

These \(A\) and \(L\) are the witnesses of the conclusion. Continuity and
the uniqueness clause are taken directly from `smoothWeightedTrace`.

The component equations \(\ell_iA(f)x=M_i\ell_iU(f)x\) follow from the
graph equivalence applied to \(y=A(f)x=W(U(f)x)\).

Let \(f\) be a left \(K\)-finite test and \(Q\) the finite rank operator
of its finite weighted trace. For every \(x\), both \(A(f)x\) and \(Qx\)
equal \(W(U(f)x)\). Hence \(A(f)=Q\), so \(A(f)\) has finite rank.

## The compact type formula

For each test \(f\), apply the last property of the closed weight with
\(U=U(f)\) and \(A=A(f)\). This gives
\[
  L(f)=\operatorname{tr}A(f)=
  \sum_i\operatorname{tr}_{H_i}\bigl(M_i\,\ell_iU(f)\iota_i\bigr),
\]
where the summand is `weightedBlock (M i) (actionOnType _ (ℓ i) (U f))`.
The sum is a `HasSum` over the set of blocks, an unconditional sum. Its
terms are complex numbers. In a finite-dimensional real normed space a
family is summable exactly when its norms are summable (Mathlib's
`summable_norm_iff`), so the compact type series converges absolutely.
