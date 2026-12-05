# The dual group of a Brylinski–Deligne cover under base change of the field

Let \(K/k\) be a field extension (`[Algebra k K]`), `p : SplitPinning G` a split pinning of an
affine group scheme over \(k\), `pK : p.BaseChange K` a base change of the pinning to \(K\) and
`Q : WeylInvariantQuadraticForm p` a Weyl-invariant quadratic form. Write \(Y\) and \(Y'\) for
the cocharacter lattices of `p` and `pK.pinning`, `pK.cocharacterEquiv : Y ≃ Y'` for their
identification and \(Q_K\) for `Q.baseChange pK`. Let \(n\) be a positive integer
(`[NeZero n]`).

The module `Langlands.Covering.BrylinskiDeligne.DualGroupBaseChange` shows that the dual group of
[the dual-group module](DualGroup.md) is the same for \((Q,n)\) and for \((Q_K,n)\). The
identification \(Y\simeq Y'\) is an equivalence of the dual modified root data. The isomorphism
theorem for pinned split groups lifts it to an isomorphism of the pinned dual groups over every
field. On complex points this isomorphism matches the central characters used to form the
L-groups.

Two local conventions of [the dual-group module](DualGroup.md) are repeated here: the root datum
of a split pinning is reduced (`SplitPinning.isReduced`), and a local instance records that the
cocharacter lattice of the split maximal torus is finitely generated
(`IsSplitTorus.finite_cocharacterLattice`).

## The lattices and the dual modified root data

The congruence lattices \(Y_{Q,n}\subseteq Y\) and \(Y'_{Q_K,n}\subseteq Y'\) are formed with
the polar bilinear forms of \(Q\) and \(Q_K\). The lattices \(Y^{sc}_{Q,n}\) and
\(Y'^{sc}_{Q_K,n}\) are spanned by the modified coroots \(n_\alpha\alpha^\vee\) with
\(n_\alpha=n/\gcd(n,Q(\alpha^\vee))\).

- `dualLatticeBaseChange pK Q n : Y_{Q,n} ≃ₗ[ℤ] Y'_{Q_K,n}` is `congruenceLatticeBaseChange` of
  [the lattice-datum base-change module](LatticeDatumBaseChange.md). Its two lattices are written
  with `QuadraticMap.polarBilin`, as in the dual modified root data of
  `Langlands.Covering.Dual.ModifiedRootDatum`. On elements it is `pK.cocharacterEquiv`
  (`coe_dualLatticeBaseChange`).
- `dualLatticeBaseChange_modifiedCoroot`: it carries the modified coroot of `p` at the root
  index `pK.indexEquiv i` to the modified coroot of `pK.pinning` at `i`
  (`congruenceLatticeBaseChange_modifiedCoroot`).
- `dualRootDatumBaseChange pK Q n` is an equivalence (`RootPairing.Equiv`) from the dual modified
  root datum of \((Q_K,n)\) (`Dual.dualModifiedRootDatum`) to that of \((Q,n)\). On weights it is
  the inverse \(Y'_{Q_K,n}\to Y_{Q,n}\) of `dualLatticeBaseChange`, on coweights its transpose,
  and on root indices `pK.indexEquiv`. The roots of the dual data are the modified coroots, which
  correspond by the previous item. The coroots are the divided roots
  \(n_\alpha^{-1}\alpha\) on the congruence lattice. They correspond because \(n_\alpha\) is the
  same for both data (`corootScale_baseChange`), and because pairing the root \(\alpha\) with
  \(y\in Y\) gives the same value as pairing the corresponding root with the image of \(y\) in
  \(Y'\) (`SplitPinning.BaseChange.root'_cocharacterEquiv`). The simp lemmas
  `dualRootDatumBaseChange_weightMap` and `dualRootDatumBaseChange_indexEquiv` give the weight map
  and the index map.

## The pinned dual groups over a field `k'`

Here \(k\), \(K\) and the field \(k'\) of definition of the dual groups lie in one universe, as
in the dual-group construction.

- `dualPinning_mem_base_support_iff`: a root index is simple for the pinned dual group
  `dualPinning Q n k'` exactly when it is simple for `p`
  (`Dual.modifiedDualPinning_simple_iff`).
- `dualPinningRootDatumBaseChange pK Q n k'` is the equivalence from the root datum of
  `dualPinning (Q.baseChange pK) n k'` to that of `dualPinning Q n k'`. It is
  `dualRootDatumBaseChange` composed on both sides with the identifications
  `Dual.modifiedDualPinningEquiv` of the root data of the pinned dual groups with the dual
  modified root data. Its index map is `pK.indexEquiv`
  (`dualPinningRootDatumBaseChange_indexEquiv`).
- `dualPinningRootDatumBaseChange_mem_base_support_iff`: the equivalence matches the simple root
  indices of the two pinned dual groups. This follows from the previous item and from
  `pK.simple_iff`, which says the same for `p` and `pK.pinning`.
- `dualPinningRootDatumBaseChange_weightMap_charOf`: the weight map of the equivalence sends the
  character of the image of \(y\in Y_{Q,n}\) in \(Y'_{Q_K,n}\) to the character of \(y\)
  (`SplitExistence.ChevalleyData.charOf`; `Dual.modifiedDualPinningEquiv_weightMap_charOf`).
- `dualPinningBaseChangeIso pK Q n k'` is the isomorphism of pinned groups
  (`SplitPinning.Iso`) from `dualPinning (Q.baseChange pK) n k'` to `dualPinning Q n k'` given
  by `SplitPinning.isoOfRootDatumEquiv` for this equivalence. It is the isomorphism chosen by the
  pinned isomorphism theorem: `SplitPinning.isoOfRootDatumEquiv` picks, by classical choice, one
  pinned isomorphism lifting the equivalence. Of the chosen isomorphism only the torus component
  is pinned down, through the given map of character lattices
  (`SplitPinning.isoOfRootDatumEquiv_torusIso`), together with the index map
  (`SplitPinning.isoOfRootDatumEquiv_indexEquiv`); the group isomorphism is known only through
  the fields of `SplitPinning.Iso`. The module uses the torus component and the square
  `SplitPinning.Iso.square` relating it to the group isomorphism, and claims no uniqueness of the
  chosen isomorphism.
- `dualPinningBaseChangeIso_charOf`: the torus isomorphism pulls the character of \(y\in
  Y_{Q,n}\) back to the character of its image in \(Y'_{Q_K,n}\)
  (`SplitPinning.isoOfRootDatumEquiv_character`).

## Complex points and the central characters

Now \(k\) and \(K\) are in `Type`, as needed to form the group `DualGroupPoints Q n` of complex
points of `dualGroup Q n ℂ`.

- `dualGroupPointsBaseChange pK Q n : DualGroupPoints (Q.baseChange pK) n ≃* DualGroupPoints Q n`
  is the isomorphism of complex points induced by the group isomorphism of
  `dualPinningBaseChangeIso pK Q n ℂ` (`rationalPoints.mapEquiv`). By
  `dualGroupPointsBaseChange_apply` it is composition with that isomorphism.
- `characterPointsEquiv_dualPinningBaseChangeIso_torusIso`: for a complex point \(x\) of the
  maximal torus \(D(Y'_{Q_K,n})\) and \(y\in Y_{Q,n}\), the character \(y\) at the image of
  \(x\) under the torus isomorphism equals the character given by the image of \(y\) in
  \(Y'_{Q_K,n}\) at \(x\) (`Diagonalizable.characterPointsEquiv`). The proof uses
  `dualPinningBaseChangeIso_charOf` and `SplitExistence.ChevalleyData.gmPoints_charOf`.
- `modifiedDualCentrePointsEquiv_dualCentrePointsEquiv_symm`: for a character \(\chi\) of
  \(Y_{Q,n}/Y^{sc}_{Q,n}\) (`LatticeQuotientCharacter Q n`), the complex point of the centre
  \(D(Y_{Q,n}/Y^{sc}_{Q,n})\) attached to \(\chi\) by `dualCentrePointsEquiv` has the values of
  \(\chi\) as its coordinates (`Dual.modifiedDualCentrePointsEquiv`, read in
  \(\mathbb C^\times\) through `Scheme.ΓSpecIso`).
- `dualCentrePoint_torusIso_baseChange`: let \(\psi\) be a character of
  \(Y'_{Q_K,n}/Y'^{sc}_{Q_K,n}\). Take the central point of \(\psi\) in the torus
  \(D(Y'_{Q_K,n})\) (through `Dual.modifiedDualCentreToTorus`). The torus isomorphism sends it to
  the central point in \(D(Y_{Q,n})\) of `latticeQuotientCharacterBaseChange pK Q n ψ`, which is
  \(\psi\) composed with \(Y_{Q,n}/Y^{sc}_{Q,n}\simeq Y'_{Q_K,n}/Y'^{sc}_{Q_K,n}\). Points of
  \(D(Y_{Q,n})\) are determined by the values of the characters
  (`Diagonalizable.characterPointsEquiv` is injective). Each value is computed with
  `Dual.characterPointsEquiv_modifiedDualCentreToTorus` and the two previous items.
- `dualGroupPointsBaseChange_dualCentreCharacter`: `dualGroupPointsBaseChange pK Q n` carries
  `dualCentreCharacter (Q.baseChange pK) n ψ` to
  `dualCentreCharacter Q n (latticeQuotientCharacterBaseChange pK Q n ψ)`. The central point is
  the torus point followed by the inclusion of the maximal torus (`coe_dualCentreCharacter`), and
  the isomorphism of pinned groups commutes with the torus inclusions (`SplitPinning.Iso.square`).

The last theorem is the compatibility `hθ` asked of the dual-group homomorphism \(\theta\) by
`numberFieldLGroupLocalGlobal` of [the local–global module](LocalGlobalLGroup.md) when the local
pushout is `dualCentreCharacter (Q.baseChange pK) n`. So
`(dualGroupPointsBaseChange pK Q n).toMonoidHom` can be used as \(\theta\) there.

## Mathematical origin and scope

Gan and Gao, §5.1, attach to the data \((Y,\Phi^\vee,Q,n)\) the modified root datum
\((Y_{Q,n},\Phi^\vee_{Q,n},X_{Q,n},\Phi_{Q,n})\), with
\(\Phi^\vee_{Q,n}=\{n_\alpha\alpha^\vee\}\) and \(\Phi_{Q,n}=\{n_\alpha^{-1}\alpha\}\). The
complex split reductive group with this root datum is the dual group of the cover, and its
centre is \(\operatorname{Hom}(Y_{Q,n}/Y^{sc}_{Q,n},\mathbb C^\times)\). In §13.2 they note that
for a split group these objects are the same over a global field \(k\) and over its completions
\(k_v\), so the local and global L-groups share one dual group. In the Library the dual groups
of \((Q,n)\) and of \((Q_K,n)\) are built from the different lattices \(Y\) and \(Y'\). This
module supplies the identification between them. It is an isomorphism of pinned groups lifting
the identification \(Y\simeq Y'\) of the lattices, and on centres it is the identification of
the character groups. The isomorphism is obtained from the Library's isomorphism theorem for
pinned split reductive groups (`SplitPinning.isoOfRootDatumEquiv`). Nothing about the extension
\(K/k\) is used beyond the base change `pK` of the pinning: no finiteness, separability or
topology.

## Sources

- W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne extensions*,
  Astérisque 398 (2018), registered as `gan-gao-2018-langlands-weissman-program` (retained PDF
  SHA-256 `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`). §5.1, printed
  pp. 212–213 (PDF pp. 230–231), on the modified root datum, the dual group and its centre.
  §13.2, printed p. 244 (PDF p. 262), on the dual group being the same over \(k\) and over
  \(k_v\).
