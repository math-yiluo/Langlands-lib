# Irreducibility of the `K_∞`-finite vectors of Harris real representations

The module `Langlands.Shimura.PEL.HarrisRealFinitePartIrreducibility` proves
`Langlands.Shimura.KottwitzReal.HarrisRealFinitePartIrreducibilityStatement D C` (module
`Langlands.Shimura.PEL.HarrisCMAutomorphicMatsushimaHeckeInputs`) as the theorem
`Langlands.Shimura.KottwitzReal.harrisRealFinitePartIrreducibility`. Assume the Harris rank
alternative: \(3\le n\), or a real place other than the distinguished one. Let \(P\) be a
`RealRepresentation D C` (an irreducible, \(K_\infty\)-admissible continuous Hilbert
representation of \(G=GG(\mathbb R)\) with its differentiated \(K_\infty\)-finite vectors) with
a central character \(\omega\). Then the \((\mathfrak g_{\mathbb C},K_\infty)\)-module of
\(K_\infty\)-finite vectors is irreducible (`IsIrreducibleGKModule P.compactAction P.lie`). This
is Harish-Chandra's theorem (Wallach, *Real Reductive Groups I*, Theorem 3.4.12), reduced to the
matrix unitary group as explained in `HarrisCMAutomorphicMatsushimaHeckeInputs.md`.

## Declarations

- `continuous_of_hasCentralCharacter`: the central character \(\chi\) of a continuous
  representation \(\pi\) on a nonzero normed space is continuous. Pick \(x\ne0\) and a functional
  \(\lambda\) with \(\lambda(x)=\|x\|\). Then \(\chi(z)=\lambda(\pi(z)x)/\lambda(x)\) is continuous,
  and so is its inverse, since \(\chi(z)\ne0\).
- `isAdmissible_of_transportNormOneAction`: let \(\pi\) be an action of the matrix unitary group
  \(U\) (places indexed by \(J\) through \(e\)) and \(\chi\) a continuous central character. If the
  transported action `transportNormOneAction σ (harrisReindexedNormOneChart D C e hpos) χ π` of
  \(G\) is admissible for \(K_\infty\), then \(\pi\) is admissible for the compact unitary
  subgroup \(K_u\). A continuous matrix representation \(\tau\) of \(K_u\) lifts to
  \(\tau'(k)=\psi(s(k))\,\tau(p(k))\) on \(K_\infty\). Here \(p\) is the unitary projection
  `harrisReindexedCompactProjection`, \(s\) the positive scalar `harrisCompactScalar`, and \(\psi\)
  the restriction of \(\chi\) to the positive scalars (`positiveScalarCharacter`). By
  `transportNormOneAction_apply_compact`, every \(K_u\)-intertwiner from \(\tau\) is a
  \(K_\infty\)-intertwiner from \(\tau'\), and the latter space is finite-dimensional.
- `harrisReindexedNormOneAction D C e hpos π`: the action \(u\mapsto\pi(\eta^{-1}(u))\) of \(U\)
  obtained from an action \(\pi\) of \(G\) through the inverse of the norm-one chart
  \(\eta=\)`harrisReindexedNormOneChart D C e hpos`. It is continuous when \(\pi\) is
  (`isContinuousRepresentation_harrisReindexedNormOneAction`). If \(\pi\) has central character
  \(\chi\), transporting it back gives \(\pi\)
  (`transportNormOneAction_harrisReindexedNormOneAction`, from `extendNormOneAction_eq`).
- `exists_pointsExp_eq_harrisUnitaryExp`: for every \(Y\) in the real Lie model of \(U\) there is
  \(X\) in the real Lie algebra of \(G\) with \(\eta^{-1}(\exp(tY))=\exp(tX)\) in \(G\) for all \(t\).
  Relabel \(Y\) to the places \(E\to\mathbb R\), and take a multiplier-zero preimage \(X\)
  (`exists_harrisNormOneLieDirection_eq`). Its unitary projection is itself, and
  `harrisReindexedNormOneChart_pointsExp` identifies \(\eta(\exp(tX))\) with \(\exp(tY)\)
  componentwise.
- `isIrreducibleGKModule_of_placeEquiv`: the conclusion for any indexing
  \(e:(E\to\mathbb R)\simeq J\) of the real places by a finite type \(J\) in the lowest universe.
- `harrisRealFinitePartIrreducibility`: the target statement, using
  \(J=\mathrm{Fin}\,|E\to\mathbb R|\).

## Proof

The core theorem `harrisUnitary_mem_of_isFiniteVector` is stated for the matrix unitary group
with places indexed by a type in the lowest universe. The proof therefore reindexes the real
places of \(E\) by \(J\). The chart \(\eta\) and the transport are those of the modules
`HarrisKottwitzNormOneTransport`, `HarrisKottwitzCompactTransport` and
`HarrisKottwitzExponentialTransport`.

The rank alternative makes every multiplier positive (`harrisMultiplier_pos`), so the norm-one
chart \(\eta:G_1\simeq U\) exists. Let \(\pi\) be the pulled-back action of \(U\). Then:

- the transport of \(\pi\) is \(P\)'s action, by the central character;
- \(\pi\) is continuous, and topologically irreducible by
  `isTopologicallyIrreducible_transportNormOneAction_iff`;
- \(\omega\) is continuous, and \(\pi\) is admissible for \(K_u\) by
  `isAdmissible_of_transportNormOneAction`;
- by `orbitSpan_transportNormOneAction`, the \(K_\infty\)-orbit span of a vector under \(P\) equals
  its \(K_u\)-orbit span under \(\pi\). So the \(K_\infty\)-finite vectors of \(P\) are exactly the
  \(K_u\)-finite vectors of \(\pi\).

The space of \(K_\infty\)-finite vectors is nonzero by `exists_isFiniteVector_ne_zero`. Let
\(W\ne0\) be a subspace of it stable under \(K_\infty\) and \(\mathfrak g_{\mathbb C}\), and let
\(W'\) be its image in the Hilbert space. Then \(W'\) consists of \(K_u\)-finite vectors. It is
\(K_u\)-stable, because \(\pi(k)w\) lies in the \(K_u\)-orbit span of \(w\), which is the
\(K_\infty\)-orbit span, contained in \(W'\). It is stable under derivatives along one-parameter
subgroups: by `exists_pointsExp_eq_harrisUnitaryExp` and the field `differentiates` of \(P\), the
derivative of \(t\mapsto\pi(\exp(tY))w\) at \(0\) is \(P\)'s Lie action of \(1\otimes X\) on \(w\),
which lies in \(W'\). The core theorem puts every \(K_u\)-finite vector, that is every
\(K_\infty\)-finite vector, in \(W'\). Hence \(W\) is everything.
