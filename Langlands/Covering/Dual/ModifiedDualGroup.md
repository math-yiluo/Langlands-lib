# The pinned split dual group of the modified covering root datum

The setting is that of `ModifiedRootDatum` in `Langlands.Covering.Dual`. The
datum `P : RootDatum ι X Y` is integral, `Q : QuadraticForm ℤ Y` is invariant under
every coreflection (`hQ`), and `n : ℕ` is positive (`hn`). The hypotheses are
`[Finite ι]`, `[P.IsReduced]` and `[Module.Finite ℤ Y]`. Write \(L\) for the
congruence lattice \(Y_{Q,n}\) = `congruenceLattice Q.polarBilin n` and
\(n_i\) for `corootScale P Q n i`. `modifiedRootDatum P Q n hn hQ` has cocharacters
\(L\) and characters `Module.Dual ℤ L`. At each index \(i\) its root is the divided
root \(\alpha_i/n_i\) (`modifiedRoot`) and its coroot is the scaled coroot
\(n_i\alpha_i^\vee\) (`modifiedCoroot`). `ι`, `X`, `Y` and the field `k` lie in one
universe `u`, because the Library's Chevalley construction requires it.

## The dual datum and its base

- `dualModifiedRootDatum P Q n hn hQ` is the flip of `modifiedRootDatum`. Its
  character lattice is \(L\) and its cocharacter lattice is
  \(\operatorname{Hom}_{\mathbb Z}(L,\mathbb Z)\). The root at \(i\) is
  \(n_i\alpha_i^\vee\in L\) (`dualModifiedRootDatum_root`), and the coroot at \(i\)
  is \(\alpha_i/n_i\) (`dualModifiedRootDatum_coroot`). Both hold by definition.
- The instance `dualModifiedRootDatum_isReduced` comes from Mathlib's
  `RootPairing.instFlipIsReduced`. That instance needs reducedness of the modified
  datum (`modifiedRootDatum_isReduced`) and torsion-freeness of \(L\), which is free
  by `free_congruenceLattice`.
- For a base `b : P.Base`, `dualModifiedBase P Q n hn hQ b` is the flip of
  `modifiedBase P Q n hn hQ b`. Its simple roots are \(n_i\alpha_i^\vee\) and its
  simple coroots are \(\alpha_i/n_i\), for \(i\) in `b.support`.
  `dualModifiedBase_support` records that its support is `b.support`.

## The group and its pinning

For a field `k` and a base `b`:

- `modifiedDualGroup P Q n hn hQ b k` is
  `basedGroup k (dualModifiedRootDatum …) (dualModifiedBase … b)`. It is the group
  scheme over `Spec k` of the Chevalley group chosen in `BasedChevalleyPinning` for
  this based reduced datum. It is connected reductive, and it is split by the
  pinning below.
- `modifiedDualPinning P Q n hn hQ b k : SplitPinning (modifiedDualGroup …)` is the
  corresponding `basedPinning`. The `Module.Free ℤ L` instance it needs is supplied
  by `free_congruenceLattice`.

The lemmas describe the pinning:

- `modifiedDualPinning_torus`: its split maximal torus is
  `Diagonalizable.groupScheme (CommRingCat.of k) L`, the torus \(D(Y_{Q,n})=\operatorname{Spec}
  k[Y_{Q,n}]\) with character lattice \(Y_{Q,n}\). This holds by definition.
- `modifiedDualPinning_rootIndex`: its root indices are the original indices `ι`.
- `modifiedDualPinning_root`: the root at \(i\) is the character
  `charOf k (modifiedCoroot P Q n hn hQ i)` of \(D(Y_{Q,n})\), so the roots of the
  dual group are the scaled coroots \(n_i\alpha_i^\vee\).
- `latticePairing_charOf_modifiedDualPinning_coroot`: the coroot at \(i\) pairs
  with the character of each \(y\in Y_{Q,n}\) to give
  \((\alpha_i/n_i)(y)\). This is `latticePairing_charOf_cocharEquiv` for the dual
  datum.
- `modifiedDualPinning_base_support` and `modifiedDualPinning_simple_iff`: the
  simple indices of the pinning are exactly the indices in `b.support`.

## Identification with the flipped modified datum

`modifiedDualPinningEquiv` is a root pairing equivalence from the pinning's root
datum to `dualModifiedRootDatum P Q n hn hQ`, namely
`ChevGroup.splitPinningEquiv`.

- `modifiedDualPinningEquiv_indexEquiv`: it is the identity on root indices.
- `modifiedDualPinningEquiv_weightMap_charOf`: it sends the character of
  \(y\in Y_{Q,n}\) to \(y\).
- `modifiedDualPinning_base_map`: it carries the pinning's base to
  `dualModifiedBase P Q n hn hQ b`. The pinning therefore induces the prescribed
  base.

## Comparison with the sources

Gan–Gao define the dual group of a Brylinski–Deligne cover as the split connected
reductive group over \(\mathbb C\) with root datum
\((Y_{Q,n},\Phi^\vee_{Q,n},X_{Q,n},\Phi_{Q,n})\). Its characters are \(Y_{Q,n}\)
and its roots are the scaled coroots. The case `k = ℂ`, with `u = 0`, is that group,
together with a pinning. Gan–Gao's \(X_{Q,n}\subset X\otimes\mathbb Q\) is the
lattice dual to \(Y_{Q,n}\). In the Library it is modelled as
`Module.Dual ℤ L`, as in `ModifiedRootDatum`.

Weissman takes the dual root datum \(\tilde\Psi^\vee=(\tilde X,\tilde Y)\) of the
modified datum and the torus \(\tilde T^\vee=\operatorname{Spec}\mathbb Z[\tilde
Y]\). His dual group \(\tilde G^\vee\) is a split reductive group scheme over
\(\mathbb Z\) built from Lusztig's integral form (Construction 1.6). The present
module works over a field, with the Library's Chevalley construction. The torus has
the same character lattice \(\tilde Y=Y_{Q,n}\), and the root datum is the same
dual datum. The pinned group over a field is determined by its based root datum up
to pinned isomorphism (Conrad, Theorem 6.1.17). In the Library, the theorem
`pinnedIsomorphism` gives a unique pinned isomorphism lifting any root pairing
equivalence that matches simple indices. This file does not prove any comparison
with Weissman's group over \(\mathbb Z\).

The group depends on the base `b` only through the choice of Chevalley data, which
the Library makes for each based datum.

## Sources

- Wee Teck Gan and Fan Gao, *The Langlands–Weissman program for Brylinski–Deligne
  extensions*, Astérisque 398 (2018), §5.1, printed pp. 212–213 (one-based PDF
  pp. 230–231 of the volume). The root datum
  \((Y_{Q,n},\Phi^\vee_{Q,n},X_{Q,n},\Phi_{Q,n})\) and the dual group
  \(\overline G^\vee\) over \(\mathbb C\). Registered as
  `gan-gao-2018-langlands-weissman-program` with SHA-256
  `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`.
- Martin H. Weissman, *Split metaplectic groups and their L-groups*,
  J. reine angew. Math. 696 (2014), §1.4 and Construction 1.6, printed pp. 95–97
  (one-based PDF pp. 7–9). The dual root datum \(\tilde\Psi^\vee=(\tilde X,\tilde
  Y)\), the torus \(\tilde T^\vee=\operatorname{Spec}\mathbb Z[\tilde Y]\) and the
  dual group \(\tilde G^\vee\). Registered as
  `weissman-2014-split-metaplectic-groups` with SHA-256
  `52b8015c678377f6f0d2e9d9995558ba8a77a8fc870bce5c252c0decb1db78b3`.
  [Published article](https://doi.org/10.1515/crelle-2012-0111)
- Brian Conrad, *Reductive group schemes*, Panoramas et Synthèses 42–43 (2014),
  Theorem 6.1.17 (Isomorphism Theorem), p. 197. Registered as
  `conrad-2014-reductive-group-schemes` with SHA-256
  `1a63a17e4ccb7e23263d65f05d93a6651262861e978e9eb0c1c53a01fd59140a`.
