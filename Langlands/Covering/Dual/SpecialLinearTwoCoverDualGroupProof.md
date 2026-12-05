# The dual group of a rank-one simply connected cover with Q = 1

The module `Langlands.Covering.Dual.SpecialLinearTwoCoverDualGroupProof` proves the proposition
`Langlands.Covering.Dual.SpecialLinearTwoCoverDualGroupStatement` of the module
`Langlands.Covering.Dual.CoverDualInstances`.

## The statement

Let `P : RootDatum ι X Y` be a reduced root datum with finitely many roots and finitely
generated cocharacters, simply connected (`P.corootSpan ℤ = ⊤`), with a base `b` that has
exactly one simple index (`e : b.support ≃ Fin 1`). Let `Q` be a quadratic form on `Y`
invariant under the coreflections, with value \(1\) at the simple coroot. Then over every field
`k` and for every degree \(n > 0\):

- for odd \(n\), the dual group of the cover, `modifiedDualPinning P Q n hn hQ b k`, is
  isomorphic as a pinned group (`SplitPinning.Iso`) to the dual group of the cover of degree
  one, `modifiedDualPinning P Q 1 Nat.one_pos hQ b k`;
- for even \(n\), it is isomorphic as a pinned group to
  `SpecialLinear.groupScheme (Fin 2) (CommRingCat.of k)`, that is \(\mathrm{SL}_2\) over `k`,
  with one of its pinnings.

This is the case \(r = 0\) of the type \(C\) statement `SymplecticCoverDualGroupStatement`,
since \(\mathrm{Sp}_2 = \mathrm{SL}_2\).

## The proof

The theorem `specialLinearTwoCoverDualGroup` is `specialLinearTwoCoverDualGroup_of` applied to
the Library's proofs of three statements of `CoverDualInstances`: `symplecticCoverDual` of
`SymplecticCoverDualStatement` (module `SymplecticCoverDualProof`), `modifiedDualGroupOfEquiv` of
`ModifiedDualGroupOfEquivStatement` (module `ModifiedDualGroupOfEquivProof`) and
`modifiedDualGroupOfFlipEquiv` of `ModifiedDualGroupOfFlipEquivStatement` (module
`ModifiedDualGroupOfFlipEquivProof`). The intermediate theorem
`specialLinearTwoCoverDualGroup_of_symplectic` supplies the last two. The theorem
`specialLinearTwoCoverDualGroup_of` derives the target from the three statements as follows.

1. *The Cartan hypothesis in rank one.* Since `b.support` has one element, any two simple
   indices `i`, `j` are equal, so `P.pairing i j = P.pairing i i = 2`
   (`RootPairing.pairing_same`), which is the only entry of Mathlib's `CartanMatrix.C 1`.
   With \(r = 0\), `Fin (0 + 1)` is `Fin 1` and `Fin.last 0` is `0`, so the hypotheses of
   `SymplecticCoverDualStatement` hold for `P`, `b`, `e`, `Q` and every \(n > 0\). It gives an
   equivalence from `P` to the modified root datum for odd \(n\), and one from the modified root
   datum to `P.flip` for even \(n\), both the identity on indices.
2. *Odd \(n\).* `ModifiedDualGroupOfEquivStatement`, applied to the first equivalence, gives
   the pinned isomorphism with the dual group of degree one.
3. *Even \(n\).* The theorem `specialLinearSimplyConnectedPinning` with \(n = 1\) gives a
   pinning `p` of `SpecialLinear.groupScheme (Fin 2) (CommRingCat.of k)` whose coroots span
   the cocharacters and whose simple indices are numbered by `e' : p.base.support ≃ Fin 1`.
   The composite `e.trans e'.symm : b.support ≃ p.base.support` matches the simple indices,
   and on the single simple index both pairings are \(2\). Since both data are reduced
   (`p.isReduced`) with spanning coroots, `corootSpanCartanEquiv` gives an equivalence
   `g : RootPairing.Equiv P p.rootDatum` extending this matching. It matches the simple
   indices in both directions. An index of `b.support` goes to a simple index of `p`, since
   `g` extends the matching. Conversely, if `g.indexEquiv i` is simple in `p`, its preimage
   under the matching is a simple index `j` of `b`; since `g` extends the matching,
   `g.indexEquiv j = g.indexEquiv i`, so injectivity of `g.indexEquiv` gives `j = i` and
   `i` is simple in `b`. Then
   `ModifiedDualGroupOfFlipEquivStatement`, applied to the second equivalence, to `p` and to
   `g`, gives the pinned isomorphism of the dual group of the cover with `p`.

## Sources

The statement is the rank-one case of the type \(C\) computation recorded in
`CoverDualInstances`, with the modified root datum and dual group of the following sources.

- Martin H. Weissman, *Split metaplectic groups and their L-groups*, J. reine angew. Math. 696
  (2014): §1.3, Construction 1.3, printed pp. 94–95, for the modified root datum; §1.4 and
  Construction 1.6, printed pp. 95–97, for the dual group; Table 1 on printed p. 133, which
  lists \(\mathrm{Sp}_{2n}\) as the dual group of \(\mathrm{Mp}(2n)\), so \(\mathrm{SL}_2\)
  for the metaplectic double cover of \(\mathrm{SL}_2\). Registered as
  `weissman-2014-split-metaplectic-groups`.
- Wee Teck Gan and Fan Gao, *The Langlands–Weissman program for Brylinski–Deligne
  extensions*, Astérisque 398 (2018): §5.1, printed pp. 212–213, for the dual group, and
  §16.1.2, printed p. 265, for the double covers of \(\mathrm{Sp}_{2r}\) with \(Q = 1\) at the
  short simple coroot. Registered as `gan-gao-2018-langlands-weissman-program`.

The sources treat the double cover (\(n = 2\)); for other degrees the statement rests on the
computation recorded in `CoverDualInstances`. The pinned isomorphisms come from the Library's
theorem `pinnedIsomorphism` (Brian Conrad, *Reductive group schemes*, Panoramas et Synthèses
42–43 (2014), Theorem 6.1.17, p. 197) through the two transfer statements.
