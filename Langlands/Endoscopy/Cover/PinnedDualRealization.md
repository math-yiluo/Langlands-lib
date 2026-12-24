# From a pinned action to the matrix splitting

Let \(D\) be a pinned complex dual group for a split pairing \(P\) with
base \(b\), realized in a matrix L-group \(L\). Write \(j\) for the torus
embedding `D.torusEmbedding` and \(x\) for the family `D.rootEmbedding` of
simple root maps. Suppose a section \(s\) gives
`IsPinnedWeilSection P b L q D s`: \(s\) is a locally constant
homomorphism into \(L\), and for each \(w\) conjugation by \(s(w)\) is the
matrix form of an automorphism of the pinned group whose action on the
character lattice is the action of \(q(w)\) up to an element of the Weyl
group of \(P\).

## The pinned realization

`IsPinnedWeilSection.isPinnedRealization` proves `IsPinnedRealization` for
\((j,x,s)\). It applies `PinnedDualGroup.isPinnedRealization` (module
`PinnedDualGroup`) to the seven theorems below, which prove the seven
statements that this result takes as hypotheses.

* `PinnedDualGroup.centralizer` (module `PinnedDualCentralizer`): an
  element \(g\) of the dual fibre, that is with \((g,1)\in L\), that
  commutes with every \(j(t)\) lies in the image of \(j\).
* `PinnedDualGroup.roots` (module `PinnedDualGroupRootsForward`): a nonzero
  cocharacter \(y\) admits a nontrivial root homomorphism
  \(\mathbb{C}\to L\) for the torus \(j\) and \(y\) exactly when \(y\) is a
  coroot of \(P\).
* `PinnedDualGroup.simpleTitsExists` (module `PinnedDualGroupSimpleTits`):
  each simple index \(a\) has a dual simple Tits element: a matrix
  \(x_a(1)u(-1)x_a(1)\), with \(u\) a root homomorphism for
  \(-\alpha_a^\vee\), that acts on \(j\) as the simple reflection.
* `PinnedDualGroup.simpleTitsUnique` (module
  `PinnedDualGroupSimpleTitsUnique`): two dual simple Tits elements for the
  same simple index are equal. With the previous item this gives the first
  part of `HasSimpleTitsLifts`, existence and uniqueness.
* `PinnedDualGroup.braid` (module `PinnedDualGroupBraid`): the dual simple
  Tits elements satisfy the braid relations, the second part of
  `HasSimpleTitsLifts`.
* `PinnedDualGroup.continuity` (module `PinnedDualContinuity`): \(j\) is
  continuous for the evaluation topology of the analytic dual.
* `PinnedDualGroup.weilSection` (module `PinnedDualWeilSection`):
  conjugation by \(s(w)\) permutes the simple root maps, and for each \(w\)
  a single Weyl correction describes its action on the whole torus.

The local constancy of \(s\) is a field of `IsPinnedWeilSection`.

`IsPinnedSplitting.isPinnedRealization` proves the same conclusion for
matrix data \((j,x,s)\) with `IsPinnedSplitting P b q L j x s`: it unpacks
the witness \(D\) and substitutes the two equalities
`D.torusEmbedding = j` and `D.rootEmbedding = x`. Both results hold for any
matrix L-group, including one obtained from an endoscopic datum through
`Data.EndoscopicDatum.matrixLGroup` (module `PinnedDualGroupLSplitting`).
Each application needs its own pinned dual group and section.

## Rational splittings

For pinning data \(d\) that is an \(F\)-splitting (`IsRationalSplitting d`),
`IsPinnedSplitting.toLGroupSplitting` composes
`IsPinnedSplitting.isPinnedRealization` with
`PinnedDualGroup.isLGroupSplitting_of_isPinnedRealization` (module
`PinnedDualGroupLSplitting`). There, for each \(\sigma\) in the Galois
group, \(\sigma^{-1}\) carries simple coroots to simple coroots
(`IsRationalSplitting.coroot_mem`), and the section permutes the simple
root maps. `IsDualSplitting.weyl_eq_one` then shows that the Weyl
correction in the field `stable` of the realization is trivial. This gives
the uncorrected torus action required by `TransferFactor.IsLGroupSplitting`.

## Sources

The pinned realization is the input of the Tits product of
Langlands–Shelstad, *On the definition of transfer factors*, Math. Ann.
278 (1987), §2.1 (Lemma 2.1.A) and §2.6, used for the factor set of
Kaletha, *On L-embeddings and double covers of tori over local fields*,
§4.1, equation (4.1.1). The L-group splitting is the Γ-splitting of
Langlands–Shelstad §1.2. The theorems of this module are consequences of
the Library results named above and state no new propositions.
