# Inputs of the global monodromy comparison for \(\mathcal F^{(0,\infty')}\)

This module states four propositions used in the proof of
`LocalFourierZeroInfinityGlobalMonodromyStatement` and does not prove
them. It also proves the general lemmas that assemble them. The module
`LocalFourierGlobalMonodromyReduction` derives the global monodromy
comparison from these four propositions and
`FourierInfinityStationaryPhaseStatement`.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

## Laumon's argument

Fix a finite field \(k\), a prime \(\ell\) different from its
characteristic and a nontrivial additive character \(\psi\) of \(k\)
with values in \(\overline{\mathbf Q}_\ell^\times\). Let \(F\) be a lisse
sheaf on \(\mathbb G_m = A - \{0\}\), tame at \(\infty\), with
\(j : \mathbb G_m \to A\) the inclusion, and let \(V\) be its restriction
to the punctured henselian trait \(\eta_0\) at the origin. In (2.5.5),
printed p. 168, Laumon identifies the generic monodromy at \(\infty'\)
of \(\mathcal F_\psi(j_!F) = \mathrm{FT}_\psi(j_!F[1])[-1]\) with
\(\mathcal F^{(0,\infty')}_\psi(V)\) in three steps:

1. The stationary phase (2.3.3.1)(iii), p. 161, with \(U = \mathbb G_m\),
   writes the generic monodromy of \(\mathrm{FT}_\psi(j_!F[1])\) at
   \(\infty'\) as the direct sum, over the points of
   \(D - \mathbb G_m = \{0, \infty\}\), of the stalks of the vanishing
   cycles of the kernel at \((0,\infty')\) and \((\infty,\infty')\).
2. Lemme (2.4.2.1)(i), p. 162, identifies the summand at \((0,\infty')\)
   with \(\mathcal F^{(0,\infty')}_\psi(V)\).
3. Lemme (2.4.2.1)(iii) identifies the summand at \((\infty,\infty')\)
   with \(\mathcal F^{(\infty,\infty')}_\psi(F|_{\eta_\infty})\), which
   vanishes because \(F\) is tame at \(\infty\) ((2.5.3), p. 165).

In the Library the stationary phase is
`FourierInfinityStationaryPhaseStatement`. Its products are taken over
the geometric points of the special fibre \(D \times \bar s\) of the
chart at \(\infty'\), and its source is the nearby stalk
\(\Psi_{S_\infty}(\overline M_K)_{\bar s}\) of the compactified transform
on the henselian trait \(S_\infty\) at \(\infty'\). The four
propositions below connect it to the field monodromy and to the local
transform.

## The four propositions

The four propositions do not share one set of hypotheses.
`InfiniteFourierTargetMonodromyStatement` quantifies over every finite
field \(k\), every prime \(\ell\) different from its characteristic and
every additive character \(\psi\), the trivial one included.
`InfiniteFourierGmSingularPointsStatement` quantifies over the finite
field \(k\) alone. The two stalk propositions take, besides \(k\) and
\(\ell\), a nontrivial additive character \(\psi\).
`zeroExtendedShift k ℓ F` is \(j_!F[1]\).

**Generic monodromy and nearby stalk.**
`InfiniteFourierTargetMonodromyStatement` says that for every bounded
constructible complex \(K\) on \(A\) and every degree \(n\) the
following holds. Let \(W\) be the field monodromy of the lisse sheaf
`infinityEndLisseSheaf k ℓ (FTψ K) n`, that is
\((\mathcal H^n\mathrm{FT}_\psi K)|_{\eta_{\infty'}}\). There is a linear
isomorphism \(\theta\) from \(W\) onto degree \(n\) of the stalk at
\(\bar s\) (`finiteFourierTargetPoint k`) of the nearby cycles
`infiniteFourierTargetNearbyCycles ℓ ψ K`. Moreover, \(\theta\)
intertwines \(W\) with the arithmetic Galois action
`rationalPointStalkAction` of the nearby-cycles action
(`IsLocalFourierStalkIdentification`). The nearby cycles here are taken
for the identity of the trait, so their stalk at \(\bar s\) is the stalk
of the transform at the geometric generic point \(\bar\eta_{\infty'}\)
(SGA 7 XIII (2.1.4)). Its degree-\(n\) cohomology is the Galois module
\((\mathcal H^n\mathrm{FT}_\psi K)_{\bar\eta_{\infty'}}\), which is the
field monodromy. This is how Laumon reads the generic monodromy in
(2.3.3.1), p. 161.

**The singular points of \(\mathbb G_m\).**
`InfiniteFourierGmSingularPointsStatement` concerns the type
`infiniteFourierSingularPoints k (gmOpen k)`. Its elements are the
geometric points of \(D \times \bar s\) that lie over \(\bar s\) and
outside \(\mathbb G_m \times \bar s\). The proposition says two things.
The image `localFourierGlobalStrictPoint k .zeroInfinity` of the closed
pair \((0,\infty')\) lies outside \(\mathbb G_m \times \bar s\). Every
singular point is the image of \((0,\infty')\) or of \((\infty,\infty')\).
These points correspond to the points of \(D - \mathbb G_m = \{0,\infty\}\)
with values in the residue field of \(\bar s\).

**The stalk at \((0,\infty')\).**
`LocalFourierZeroInfinityGlobalStalkStatement` takes \(\psi \ne 1\), a
lisse \(F\) on \(\mathbb G_m\) and a lisse \(V\) on the punctured trait at
the origin with \(F|_{\eta_0} \cong V\). It provides three things:

- a system `S` of vanishing-cycles maps on the global chart
  `LocalFourierPhase.globalChart k .zeroInfinity` satisfying
  `VanishingCyclesMaps.IsSystem`;
- a system `T : LocalFourierSystem k`;
- an isomorphism \(d\) from degree \(-1\) of the stalk at the image of
  \((0,\infty')\) of `localFourierGlobalVanishingCycles ℓ ψ .zeroInfinity`
  of \(j_!F[1]\) onto `localFourierZeroInfinity ℓ ψ V`.

The isomorphism \(d\) intertwines the action
`localFourierGlobalStalkAction` of `S` with
`localFourierZeroInfinityAction` of `T`. This is Lemme (2.4.2.1)(i).

**The stalk at \((\infty,\infty')\).**
`LocalFourierInfinityInfinityGlobalVanishingStatement` takes \(\psi \ne 1\)
and a lisse \(F\) on \(\mathbb G_m\) tame at \(\infty\)
(`IsTameLisseAt k ℓ .infinity F`). It says that degree \(-1\) of the stalk
at the image of \((\infty,\infty')\) of the global vanishing cycles of
\(j_!F[1]\) is zero. By Lemme (2.4.2.1)(iii) this stalk is
\(\mathcal F^{(\infty,\infty')}_\psi(F|_{\eta_\infty})\), which vanishes
for tame inputs by (2.5.3).

## General lemmas

- `CategoryTheory.Limits.Fan.IsLimit.isIso_map_proj_of_isZero`: in a
  preadditive category, let \(P\) be the limit of a finite fan. An
  additive functor \(G\) that kills every factor other than the one at
  \(j_0\) sends the projection \(\pi_{j_0}\) to an isomorphism. The fan
  is a biproduct, and \(G\) applied to \(\sum_j \pi_j \iota_j = 1\)
  leaves only the term at \(j_0\).
- `localFourierGlobalStrictPoint_zeroInfinity_comp`: the image of
  \((0,\infty')\) lies over the geometric special point \(\bar s\) of the
  trait at \(\infty'\). It follows from `localFourierGlobalPoint_comp`.
- `infinityEndLisseSheafShiftIso`:
  \((\mathcal H^a(K[n]))|_{\eta_\infty} \cong
  (\mathcal H^{a'}K)|_{\eta_\infty}\) for \(n + a = a'\), the pullback of
  `curveCohomologySheafShiftIso`.
- `isAdicLisseSheaf_zeroExtendedShift`: the cohomology sheaves of
  \(j_!F[1]\) restricted to \(\mathbb G_m\) are lisse. They are those of
  \(j_!F\) shifted by one, by
  `isAdicLisseSheaf_zeroExtendedLisseCohomology_restriction`.
- `IsLocalFourierStalkIdentification.trans_iso` and
  `IsLocalFourierStalkIdentification.trans_equiv`: a stalk identification
  can be composed on the target with an isomorphism of stalks that
  intertwines the actions, and on the source with an equivalence of
  representations.
- `pointCohomologyFunctor ℓ F n` is the degree-\(n\) stalk coefficient
  functor of a complex on the point `Spec F`. It is the derived direct
  image to `Spec ℤ`, then the derived coefficient sections, then the
  \(n\)-th homology. `additive_pointCohomologyFunctor` proves that it is
  additive: each factor is additive, by
  `Functor.additive_rightDerivedFunctor` and
  `additive_derivedHomologyFunctor`.
