# The centre model is the centre of the pinned dual group, given the root-kernel description

The setting is that of `ModifiedDualCentre` in `Langlands.Covering.Dual`: an integral
root datum `P : RootDatum ι X Y` with `[Finite ι]` and `[P.IsReduced]`, a
coreflection-invariant quadratic form `Q : QuadraticForm ℤ Y` (`hQ`) on the finitely
generated lattice `Y`, a positive integer `n` (`hn`), a field `k` and a base
`b : P.Base`, with `ι`, `X`, `Y` and `k` in one universe `u`. Write \(L\) for the
congruence lattice \(Y_{Q,n}\) and \(Y^{sc}_{Q,n}\subseteq L\) for the span of the
scaled coroots \(n_i\alpha_i^\vee\). The pinned dual group is
`modifiedDualGroup P Q n hn hQ b k`, with split pinning `modifiedDualPinning P Q n hn hQ b k`
and split maximal torus \(D(L)\). The centre model is the diagonalizable group
\(D(L/Y^{sc}_{Q,n})\), mapped into the dual group by `modifiedDualCentreHom P Q n hn hQ k b`
through \(D(L)\).

## Statements

- `exists_modifiedDualPinning_root_eq`: every element of
  `roots (modifiedDualPinning P Q n hn hQ b k).inclusion`, the roots of the dual group
  at its split maximal torus, is `(modifiedDualPinning P Q n hn hQ b k).rootDatum.root j`
  for some index `j`.
- `modifiedDualPinning_root_mem_roots`: conversely, every root of the pinning's root
  datum is a root of the dual group at its maximal torus.
- `isSchemeTheoreticCenter_modifiedDualCentreHom`: if
  `SplitRootKernelCenterStatement.{u}` holds, then
  `IsSchemeTheoreticCenter (modifiedDualCentreHom P Q n hn hQ k b)`. That is, the map
  is a closed subgroup and, over every scheme `U` over `Spec k`, its image on
  `U`-points is exactly the set of central `U`-points of the dual group.
- `isCentral_modifiedDualCentreHom`: under the same hypothesis the map is central
  (`IsCentral`).

`SplitRootKernelCenterStatement` is an explicit hypothesis of the last two
theorems. This file does not prove it, so it does not establish unconditionally
that the centre model is the centre of the dual group.

## Proofs

The two root lemmas are the second component of the pinning's `isRootDatum` field,
which identifies the range of the pinning's root map with `roots` of the inclusion
of its torus.

For the main theorem, closedness is `isClosedSubgroup_modifiedDualCentreHom`. For the
equality of subgroup functors, fix a test scheme `U` and a point `g` of the dual
group over `U`. `SplitRootKernelCenterStatement`, applied to the data of
`modifiedDualPinning` (its `isConnectedReductive`, `isSplitTorus` and
`isMaximalTorus` fields), says that `g` is central exactly when `g` is the image of
a point `t` of \(D(L)\) at which every root of the dual group at its maximal torus
takes the value `1`. By the two root lemmas these roots are the roots of the
pinning's root datum, and `exists_modifiedDualCentreToTorus_iff_root` says that
such a `t` is exactly the image of a point of the centre model. Composing with the
torus inclusion identifies the central points with the image of
`modifiedDualCentreHom`. The centrality statement is
`IsSchemeTheoreticCenter.isCentral`.

## Sources

- Wee Teck Gan and Fan Gao, *The Langlands–Weissman program for Brylinski–Deligne
  extensions*, Astérisque 398 (2018), §5.1, printed p. 213 (one-based PDF p. 231 of
  the volume): the centre of the dual group is
  \(Z(\overline G^\vee)=\operatorname{Hom}_{\mathbb Z}(Y_{Q,n}/Y^{sc}_{Q,n},\mathbb
  C^\times)\). Registered as `gan-gao-2018-langlands-weissman-program`. The
  theorem here is the scheme-theoretic form of that identification over any field,
  under the hypothesis `SplitRootKernelCenterStatement`.
- Brian Conrad, *Reductive group schemes* (2014), Theorem 3.3.4 and its proof,
  pp. 98–99 (page numbers printed on the registered copy, which numbers the
  article from 1), registered as `conrad-2014-reductive-group-schemes`: the
  content of `SplitRootKernelCenterStatement`, specialized to a field and a split
  maximal torus.
