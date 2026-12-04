# Rigidity of normalized cuspidal inducing data and their exponents: proof

`Langlands.Global.normalizedCuspidalInducingDataRigidity` proves
`Langlands.Global.NormalizedCuspidalInducingDataRigidityStatement.{u, uQ}`,
unchanged, with both universe parameters: `u` for the number field and the
local carriers, and `uQ` for the factor universe of the spectral
presentations.
[Target statement](NormalizedCuspidalInducingDataRigidityStatement.md)

## What is proved

Let \(F\) be a number field. Besides `[Field F]` and `[NumberField F]`,
the statement takes the instance `[CompactSpace (AdeleQuotient F)]` as an
input. This is no restriction: `Langlands.Global.compactSpace_adeleQuotient`
(`Langlands/Global/AdeleQuotientCompactProof.lean`) proves it for every
number field. Both results used below take the same instance, and the
proof passes it to them unchanged.

Let `T i` (\(i<k\)) and `T' j` (\(j<k'\)) be
cuspidal operator realizations of \(\mathrm{GL}_{m_i+1}\) and
\(\mathrm{GL}_{m'_j+1}\) over \(F\), each trivial on its positive split
centre (`IsTrivialOnSplitCentre`), with block ranks summing to \(r+1\) on
both sides. Let \(z_i, z'_j\in\mathbb C\) be exponents. The hypotheses
concern the shifted realizations
`(T i).heckeDeterminantTwist (HeckeCharacter.normPower F (z i))`, that is
\(T_i\otimes\lvert\det\rvert_{\mathbb A_F}^{z_i}\), and the same on the
primed side. The statement supplies spectral presentations `P i`, `P' j` of
the shifted realizations with irreducible admissible finite local
components (`h i`, `h' j`). At every finite place \(v\notin S\) all these
local components are spherical, and the two normalized standard block
inductions to \(\mathrm{GL}_{r+1}(F_v)\) have a common irreducible
admissible subquotient `A` with a nonzero \(\mathrm{GL}_{r+1}(\mathcal
O_v)\)-fixed vector. The conclusion is a bijection
`e : Fin k ≃ Fin k'` with `z i = z' (e i)` and equal positive-rank classes
`PositiveRankCuspidalClass.ofFixedRank (T i).isoClass =
PositiveRankCuspidalClass.ofFixedRank (T' (e i)).isoClass`. This class
equality includes equality of the ranks \(m_i = m'_{e(i)}\).

## Proof

The Lean proof combines two results of the Library.

1. `Langlands.Global.cuspidalInducingDataRigidity`
   (`Langlands/Global/Factors/CuspidalInducingDataRigidityProof.lean`)
   proves `CuspidalInducingDataRigidityStatement.{u, uQ}`. It is applied to
   the shifted families
   `fun i => (T i).heckeDeterminantTwist (HeckeCharacter.normPower F (z i))`
   and
   `fun j => (T' j).heckeDeterminantTwist (HeckeCharacter.normPower F (z' j))`.
   The given presentations `P`, `P'` are presentations of exactly these
   realizations. With `h`, `h'`, `S` and the local hypothesis, they are passed
   unchanged: the local hypothesis of the target is word for word the one of
   `CuspidalInducingDataRigidityStatement` for the shifted families. The
   result is a bijection `e : Fin k ≃ Fin k'` such that, for every `i`, the
   full shifted classes `⟨m i, ((T i).heckeDeterminantTwist _).isoClass⟩` and
   `⟨m' (e i), ((T' (e i)).heckeDeterminantTwist _).isoClass⟩` are equal.
   [Full-class rigidity](CuspidalInducingDataRigidityProof.md)
2. `Langlands.Global.cuspidalInducingExponentRecovery`
   (`Langlands/Global/Factors/CuspidalInducingExponentRecoveryProof.lean`)
   proves `CuspidalInducingExponentRecoveryStatement.{u}`. For each `i` it is
   applied to `T i`, `T' (e i)`, `z i`, `z' (e i)`, the split-centre
   triviality of `T i` and of `T' (e i)`, and the class equality from step 1.
   `PositiveRankCuspidalClass.ofFixedRank c` is by definition the pair
   `⟨r, c⟩`, so that equality is the input of the recovery statement as it
   stands. The recovery gives `z i = z' (e i)` and equality of the original
   classes of `T i` and `T' (e i)`. In outline, it transports the central
   character through the equivalence of the shifted realizations. On the
   positive real scalar ideles the original central characters are trivial.
   There the shifted ones become \(t\mapsto\exp(zn[F:\mathbb Q]t)\) and
   \(t\mapsto\exp(z'n[F:\mathbb Q]t)\) in a real logarithmic coordinate,
   where \(n\) is the common rank, and comparing derivatives at zero gives
   the equality of exponents. The common
   determinant twist then cancels on the operator classes.
   [Exponent and class recovery](CuspidalInducingExponentRecoveryProof.md)

The same bijection `e` serves for both conclusions, so the proof is the
term `⟨e, fun i => cuspidalInducingExponentRecovery … (he i)⟩`. The
inspected axioms of the theorem are `propext`, `Classical.choice` and
`Quot.sound`.

## Relation to the sources

Getz–Hahn, *An Introduction to Automorphic Representations* (2024),
printed p. 287 (PDF p. 299), sets up the data of Theorem 10.7.2 as
follows. Let \(\sum_{i=1}^k n_i=\sum_{j=1}^{k'}n'_j=n\). Each \(\sigma_i\)
is a cuspidal automorphic representation of
\(A_{\mathrm{GL}_{n_i}}\backslash\mathrm{GL}_{n_i}(\mathbb A_F)\), and each
\(\sigma'_j\) is one of
\(A_{\mathrm{GL}_{n'_j}}\backslash\mathrm{GL}_{n'_j}(\mathbb A_F)\). Then
\(\sigma=\bigotimes_{i=1}^k\sigma_i\) and
\(\sigma'=\bigotimes_{j=1}^{k'}\sigma'_j\) are the external tensor products.
They are representations of the split-centre quotients of the Levi
subgroups \(\mathrm{GL}_{n_1}\times\dots\times\mathrm{GL}_{n_k}\) and
\(\mathrm{GL}_{n'_1}\times\dots\times\mathrm{GL}_{n'_{k'}}\) of the
standard parabolics \(P\) and \(P'\) of types \((n_1,\dots,n_k)\) and
\((n'_1,\dots,n'_{k'})\). The parameters are tuples of block parameters,
\(\lambda=(\lambda_1,\dots,\lambda_k)\in\mathbb C^k\) and
\(\lambda'=(\lambda'_1,\dots,\lambda'_{k'})\in\mathbb C^{k'}\). Theorem
10.7.2, which is Jacquet–Shalika's Theorem (4.4), reads as follows. Let \(S\)
be a finite set of places containing the infinite ones such that
\(I(\sigma,\lambda)\) and \(I(\sigma',\lambda')\) are unramified outside
\(S\). Suppose that for \(v\notin S\) the irreducible unramified
subquotients of \(I(\sigma_v,\lambda)\) and \(I(\sigma'_v,\lambda')\) are
isomorphic. Then \(k=k'\), and a permutation \(\tau\) gives
\(\sigma_i\cong\sigma'_{\tau(i)}\) and \(\lambda_i=\lambda'_{\tau(i)}\).

In the Lean statement each individual \(\sigma_i\) (resp. \(\sigma'_j\)) is
a realization `T i` (resp. `T' j`) trivial on the positive split centre of
its own block, of rank \(n_i=m_i+1\) (resp. \(n'_j=m'_j+1\)). The block
parameters \(\lambda_i\) and \(\lambda'_j\) are `z i` and `z' j`, and the
bijection `e` plays the role of \(\tau\). By equation (10.1) and the
description of the local factors on printed pp. 270–271 (PDF pp. 282–283),
\(I(\sigma_v,\lambda)\) is the normalized induction from \(P\) of
\(\bigotimes_i\sigma_{i,v}\otimes\lvert\det\rvert_v^{\lambda_i}\). In the
statement this is the canonical normalized block induction of the local
components of the shifted realizations.

The local hypothesis of the Lean statement is the one of Theorem 10.7.2,
tested place by place. At every finite place \(v\notin S\) it asks for an
irreducible subquotient common to the two block inductions with a nonzero
\(\mathrm{GL}_{r+1}(\mathcal O_v)\)-fixed vector. The remark after Theorem
10.7.1, printed pp. 286–287 (PDF pp. 298–299), notes that at almost every
place \(I(\sigma_v,\lambda)\) has a unique irreducible unramified
subquotient. So at such a place a common spherical subquotient is the
same as an isomorphism of the two unramified subquotients. As in the
book, only finite places are compared. The statement has no counterpart of
Corollary 10.7.3 on the same page. That corollary assumes instead one
irreducible subquotient common to the two global induced representations
\(I(\sigma,\lambda)\) and \(I(\sigma',\lambda')\), and it is deduced from
the theorem.

The passage before Theorem 10.7.5, printed p. 288 (PDF p. 300), writes a cuspidal representation as
\(\pi_i=\lvert\det\rvert^{\lambda_i}\pi_i^1\) with \(\pi_i^1\) on the
split-centre quotient. This is the decomposition that step 2 inverts. The
registered source is `getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.

Jacquet–Shalika, *On Euler products and the classification of automorphic
forms II* (1981), Theorem (4.4), printed p. 809 (PDF p. 34), shows that
two cuspidal data whose induced representations have the same unramified
component at almost all places are associate: after a permutation they
have the same block sizes and equivalent cuspidal representations
(printed p. 808, PDF p. 33). There the cuspidal representations are not
normalized, so a shift by \(\lvert\det\rvert^{z}\) is part of the
representation. Step 1 is that comparison. Step 2 separates
each matched full class into its exponent and its class on the
split-centre quotient, which is the form of Getz–Hahn Theorem 10.7.2. The
registered source is `jacquet-shalika-1981-euler-ii`, SHA-256
`4d3f68841a558631a1624482d497665c2b52059bb9e0b7333948b8d1610b57d8`.
