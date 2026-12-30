# The natural projection of the L-group of a z-extension

`Langlands.Endoscopy.Global.Realization.ZDualProjectionStatement` isolates the
extension $^LH_1\to{}^LZ_1$ of $\widehat H_1\to\widehat Z_1$ in
Kottwitz and Shelstad, *Foundations of twisted endoscopy*, §2.2, p. 21,
immediately before Lemma 2.2.A (`kottwitz-shelstad-1999-foundations-twisted-endoscopy`,
SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`).
This is a derived statement about the matrix coordinates of that map over a
number field. The source uses the dual exact sequence and compatible splittings.
The hypotheses below specify the part of this compatibility used to obtain the
projection from a [dual realization](../TwistedTransferFactor/ZPairMatrix.md).

Write $H$ for the group `R.group.G` realizing the endoscopic datum, and
$Z_1\to H_1\xrightarrow{p} H$ for the z-extension `z`. Fix a dual model `M` for
$H_1$, a matrix realization `d` over the Weil group and a Galois splitting
section `s` in the sense of [KernelCharacter](KernelCharacter.md). Assume that

* `d.s` is the pullback of `s` and acts on the new centre by the prescribed
  Galois action,
* on one pair of maximal tori related by a map over $p$, `d.i` is given by
  pullback of characters of the cocharacter lattices,
* `d.new` is given by the chosen maximal torus embedding and pullback along
  $X_*(T_1)\to\pi_1(H_1)$, and
* for each Weil element some lift to the endoscopic extension acts on the old
  dual group as `d.s` does through `d.i`.

The conclusion gives a `CentralDualProjection` for the inclusion of $Z_1$.
Its continuous cocycle into $\widehat Z_1$ is trivial on both `d.s` and `d.i`.
On **every** maximal torus of $H_1$ with a factorization of the inclusion of
$Z_1$, it is restriction of characters along the map on geometric
cocharacters. Pairing the cocycle with the Weil coordinate gives the
homomorphism to $\widehat Z_1\rtimes W$. The existence of the matrix
realization and the lifting of the endoscopic extension are separate issues.
