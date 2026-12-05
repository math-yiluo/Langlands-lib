# The dual group of a cover whose modified root datum is the dual datum

The module `Langlands.Covering.Dual.ModifiedDualGroupOfFlipEquivProof` proves
`Langlands.Covering.Dual.modifiedDualGroupOfFlipEquiv`, whose type is exactly
`Langlands.Covering.Dual.ModifiedDualGroupOfFlipEquivStatement.{u}` from
[`CoverDualInstances`](CoverDualInstances.md), at an arbitrary universe `u`, with no added
hypothesis. The proof uses `rootPairingEquivFlip`, the flip of an equivalence of root pairings,
with its index lemma `rootPairingEquivFlip_indexEquiv`.

## The statement

Let `P : RootDatum ι X Y` be reduced, with `[Finite ι]` and `[Module.Finite ℤ Y]`, let
`Q : QuadraticForm ℤ Y` be invariant under every coreflection (`hQ`) and let `n > 0` (`hn`).
Suppose there is an equivalence `f` from `modifiedRootDatum P Q n hn hQ` to the dual datum
`P.flip` that is the identity on indices. Then for every base `b` of `P`, field `k`, affine
group scheme `H` over `Spec k` with a pinning `p : SplitPinning H`, and equivalence `g` from `P`
to `p.rootDatum` such that `i ∈ b.support` exactly when `g.indexEquiv i` is a simple index of
`p`, the dual group of the cover, the pinned group `modifiedDualPinning P Q n hn hQ b k`, is
isomorphic to `p` as a pinned group: `Nonempty (SplitPinning.Iso (modifiedDualPinning P Q n hn
hQ b k) p)`.

## The flip of an equivalence

Mathlib's `RootPairing.Equiv P₁ P₂` has a covariant weight map `M₁ → M₂`, a contravariant
coweight map `N₂ → N₁` and a bijection of indices. `rootPairingEquivFlip f` is the equivalence
`P₁.flip ≃ P₂.flip` of the flipped pairings (weights and coweights exchanged) with:

- weight map the inverse `f.coweightEquiv.symm : N₁ → N₂` of the coweight equivalence;
- coweight map the inverse `f.weightEquiv.symm : M₂ → M₁` of the weight equivalence;
- the same index bijection `f.indexEquiv`.

The three compatibilities follow from those of `f`:

- Transposition: \(\langle m_2, f_N^{-1}(n_1)\rangle_{P_2} = \langle f_M^{-1}(m_2), n_1\rangle_{P_1}\)
  is the transposition identity of `f` (`RootPairing.Hom.weight_coweight_transpose_apply`)
  evaluated at `f.coweightEquiv.symm n₁` and `f.weightEquiv.symm m₂`.
- Roots of the flips: the coweight map of `f` sends the coroot of `P₂` at `f.indexEquiv i` to
  the coroot of `P₁` at `i` (`RootPairing.Hom.coroot_coweightMap_apply`), so its inverse sends
  the coroot of `P₁` at `i` to the coroot of `P₂` at `f.indexEquiv i`.
- Coroots of the flips: the weight map of `f` sends the root of `P₁` at `f.indexEquiv.symm j` to
  the root of `P₂` at `j` (`RootPairing.Hom.root_weightMap_apply`), so its inverse sends the
  root of `P₂` at `j` to the root of `P₁` at `f.indexEquiv.symm j`.

Both maps are bijective as inverses of linear equivalences.

## The proof of the theorem

Given `f`, `b`, `k`, `H`, `p`, `g` and the support condition `hg`:

1. `rootPairingEquivFlip f` is an equivalence from the flip of the modified datum, which is
   `dualModifiedRootDatum P Q n hn hQ` by definition, to `P.flip.flip`. Mathlib's
   `RootPairing.flip_flip` holds by `rfl`, so this is an equivalence `e₁` to `P` itself; the
   proof only states its type.
2. The composite `e = g ∘ e₁ ∘ modifiedDualPinningEquiv P Q n hn hQ b k` (Mathlib's
   `RootPairing.Equiv.comp`) is an equivalence from the root datum of
   `modifiedDualPinning P Q n hn hQ b k` to `p.rootDatum`.
3. Its index map sends `a` to `g.indexEquiv (f.indexEquiv a)`, because
   `modifiedDualPinningEquiv` is the identity on indices
   (`modifiedDualPinningEquiv_indexEquiv`, by definition) and so is the flip of `f`
   (`rootPairingEquivFlip_indexEquiv`). The hypothesis on `f` turns this into
   `g.indexEquiv a`.
4. The simple indices of `modifiedDualPinning P Q n hn hQ b k` are those of `b`
   (`modifiedDualPinning_simple_iff`), so with step 3 the support condition of
   `Langlands.GroupScheme.pinnedIsomorphism` for `e` is exactly `hg`.
5. `pinnedIsomorphism` (the Library's proof of `PinnedIsomorphismStatement`), applied over `k`
   to the groups `modifiedDualGroup P Q n hn hQ b k` and `H`, the pinnings
   `modifiedDualPinning P Q n hn hQ b k` and `p`, and the equivalence `e`, gives a unique
   pinned isomorphism lifting `e`; the theorem keeps its existence. The affineness instance of
   the dual group is found by instance search as
   `Langlands.GroupScheme.SplitExistence.ChevalleyData.ChevGroup.isAffineHom_H` (module
   `Langlands.GroupScheme.SplitExistence.BasedChevalleyPinning`), since `modifiedDualGroup` is
   by definition the group of a Chevalley group; that of `H` is a hypothesis of the statement.

The proof uses the published modified dual group, its pinning and the identification
`modifiedDualPinningEquiv` from [`ModifiedDualGroup`](ModifiedDualGroup.md), and declares none of
them again. Its axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Sources

- Martin H. Weissman, *Split metaplectic groups and their L-groups*, J. reine angew. Math. 696
  (2014): §1.3, Construction 1.3, printed pp. 94–95 (one-based PDF pp. 6–7), for the modified
  root datum, and §1.4 with Construction 1.6, printed pp. 95–97 (PDF pp. 7–9), for the dual
  group as the group of the dual of the modified root datum. Registered as
  `weissman-2014-split-metaplectic-groups`.
- Wee Teck Gan and Fan Gao, *The Langlands–Weissman program for Brylinski–Deligne extensions*,
  Astérisque 398 (2018), §5.1, printed pp. 212–213 (one-based PDF pp. 230–231 of the volume),
  for the modified root datum and the dual group. Registered as
  `gan-gao-2018-langlands-weissman-program`.
- Brian Conrad, *Reductive group schemes*, Panoramas et Synthèses 42–43 (2014), Theorem 6.1.17
  (Isomorphism Theorem), printed p. 197, of which `Langlands.GroupScheme.pinnedIsomorphism`
  proves the full-faithfulness part over fields. Registered as
  `conrad-2014-reductive-group-schemes`.

The flip of an equivalence and the composition in steps 1–3 are elementary; they are not taken
from these sources, which identify the dual group up to isomorphism through its root datum.
