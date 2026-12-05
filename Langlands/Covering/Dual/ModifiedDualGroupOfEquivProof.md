# The dual group of a cover whose modified root datum is the original one

`Langlands.Covering.Dual.modifiedDualGroupOfEquiv` proves exactly
`Langlands.Covering.Dual.ModifiedDualGroupOfEquivStatement` of the module
[`CoverDualInstances`](CoverDualInstances.md), at an arbitrary universe `u`, with no
added hypothesis. The setting is the one of that statement. `P : RootDatum ι X Y` is a
reduced root datum with `[Finite ι]` and `[Module.Finite ℤ Y]`. `Q : QuadraticForm ℤ Y`
is invariant under every coreflection (`hQ`), and `n` is a positive degree (`hn`).
Write \(Y_{Q,n}\) for `congruenceLattice Q.polarBilin n` and \(n_i\) for
`corootScale P Q n i`, so \(n_i = n/\gcd(n, Q(\alpha_i^\vee))\). Assume an equivalence
`f : RootPairing.Equiv P (modifiedRootDatum P Q n hn hQ)` that is the identity on
indices. Then for every base `b : P.Base` and every field `k`, the theorem gives a
pinned isomorphism (`SplitPinning.Iso`) from `modifiedDualPinning P Q n hn hQ b k` to
`modifiedDualPinning P Q 1 Nat.one_pos hQ b k`.

## Conventions

A Mathlib `RootPairing.Equiv P₁ P₂` has a covariant weight map, a contravariant
coweight map (`coweightEquiv : N₂ ≃ₗ N₁`) and an index equivalence. `RootPairing.Equiv.comp g f`
applies `f` first, and `RootPairing.Equiv.symm` inverts an equivalence.

## Auxiliary declarations

- `rootPairingEquivFlip e`: an equivalence `e` of root pairings `P₁ ≃ P₂` gives an
  equivalence of the flipped pairings `P₁.flip ≃ P₂.flip` with the same index map.
  Its weight map is `e.coweightEquiv.symm` and its contravariant coweight map is
  `e.weightEquiv.symm`. The transposition condition is Mathlib's
  `RootPairing.Equiv.toLinearMap_weightEquiv`, evaluated at the inverse images. The
  conditions on roots and coroots are the conditions of `e` on coroots and roots, with
  the index map inverted. `rootPairingEquivFlip_indexEquiv` records that the index map
  is the one of `e`. Mathlib has no such construction.
- `corootScale_one`: every coroot scale of degree one is \(1\), since
  \(1/\gcd(1, q) = 1\).
- `modifiedRootDatumOneEquiv P Q hQ`: an equivalence from `P` to
  `modifiedRootDatum P Q 1 Nat.one_pos hQ`, the identity on indices
  (`modifiedRootDatumOneEquiv_indexEquiv`). The Library's
  `BrylinskiDeligne.congruenceLattice_one` gives \(Y_{Q,1} = Y\), so `LinearEquiv.ofTop`
  makes the inclusion \(Y_{Q,1}\to Y\) a linear equivalence. This inclusion is the
  coweight map. The weight map is the composite of `P.toPerfPair : X ≃ Dual Y` with the
  dual of the inclusion. The transposition condition holds by definition. The modified
  coroot \(n_i\alpha_i^\vee\) is \(\alpha_i^\vee\) because \(n_i = 1\)
  (`coe_modifiedCoroot`). The modified root is \(\alpha_i\) restricted to \(Y_{Q,1}\),
  by `corootScale_mul_modifiedRoot_apply`, which states
  \(n_i\cdot(\alpha_i/n_i)(y) = \langle\alpha_i, y\rangle\). This is the case \(n=1\) of
  `ModifiedRootDatumScaleStatement`; the proof builds the equivalence directly and does not
  use that statement.

## Proof of the theorem

1. `g`, the composite of the inverse of `f` with `modifiedRootDatumOneEquiv P Q hQ`, is
   an equivalence from the modified datum of degree \(n\) to the one of degree \(1\).
2. `rootPairingEquivFlip g` is an equivalence between their flips, the dual modified
   data `dualModifiedRootDatum P Q n hn hQ` and `dualModifiedRootDatum P Q 1 Nat.one_pos hQ`.
3. Composing with `modifiedDualPinningEquiv P Q n hn hQ b k` on the source side and the
   inverse of `modifiedDualPinningEquiv P Q 1 Nat.one_pos hQ b k` on the target side gives
   an equivalence `e` between the root data of the two pinnings.
4. The index maps of both `modifiedDualPinningEquiv` and of `modifiedRootDatumOneEquiv` are
   the identity. The index map of `e` is therefore the inverse of the index map of `f`,
   which is the identity because `f` is the identity on indices.
5. Both pinnings have simple indices `b.support` (`modifiedDualPinning_simple_iff`), so
   `e` matches simple indices. The Library's theorem
   `Langlands.GroupScheme.pinnedIsomorphism` (the statement
   `PinnedIsomorphismStatement`) then gives a pinned isomorphism lifting `e`. Its
   `IsAffineHom` hypotheses are supplied by the instance
   `SplitExistence.ChevalleyData.ChevGroup.isAffineHom_H` for the Chevalley groups behind
   `modifiedDualGroup`. The proof keeps this isomorphism and discards its uniqueness and
   its lattice equations.

The theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Comparison with the sources

In degree \(n=1\), Weissman's Construction 1.3 gives \(n_i = 1\) and
\(\tilde Y = \{y \in Y : B(y,y') \in \mathbb Z \text{ for all } y'\} = Y\), so the
modified root datum is the original one. In Gan–Gao §5.1, \(Y_{Q,1} = Y\cap Y^*\) is
\(Y\), because \(B_Q\) is integral, and \(n_\alpha = 1\). The quadruple
\((Y_{Q,n},\Phi^\vee_{Q,n},X_{Q,n},\Phi_{Q,n})\) that defines the dual group is then
\((Y,\Phi^\vee,X,\Phi)\): the dual group of the cover of degree one has character lattice
\(Y\) and roots the coroots of the linear group, so it is the Langlands dual group of the
linear group. `modifiedRootDatumOneEquiv` is the Lean form of this observation. The theorem itself
follows from the Isomorphism Theorem for pinned split reductive groups (Conrad,
Theorem 6.1.17), which is `Langlands.GroupScheme.pinnedIsomorphism` in the Library:
equivalent based root data give isomorphic pinned groups.

## Sources

- Martin H. Weissman, *Split metaplectic groups and their L-groups*, J. reine angew.
  Math. 696 (2014), §1.3, Construction 1.3, printed pp. 94–95 (one-based PDF pp. 6–7),
  for the modified root datum; §1.4 and Construction 1.6, printed pp. 95–97 (PDF
  pp. 7–9), for the dual group. Registered as `weissman-2014-split-metaplectic-groups`.
- Wee Teck Gan and Fan Gao, *The Langlands–Weissman program for Brylinski–Deligne
  extensions*, Astérisque 398 (2018), §5.1, printed pp. 212–213 (one-based PDF
  pp. 230–231 of the volume), for the modified root datum and the dual group.
  Registered as `gan-gao-2018-langlands-weissman-program`.
- Brian Conrad, *Reductive group schemes*, Panoramas et Synthèses 42–43 (2014),
  Theorem 6.1.17 (Isomorphism Theorem), p. 197. Registered as
  `conrad-2014-reductive-group-schemes`.
