# Dual groups of the covers of type `C`: proof

This module proves `Langlands.Covering.Dual.SymplecticCoverDualGroupStatement`, stated in the
module `Langlands.Covering.Dual.CoverDualInstances`. The theorem is
`Langlands.Covering.Dual.symplecticCoverDualGroup`, at an arbitrary universe level `u`, with no
added hypothesis.

## The statement

Let `P` be a reduced root datum with roots indexed by a finite type `ι`, weights `X` and
coweights `Y`, whose coroots span `Y` (simply connected). Let `b` be a base whose simple indices
are numbered by `e : b.support ≃ Fin (r + 1)` so that the simple pairings form the Cartan matrix
`C_{r+1}` (`CartanMatrix.C (r + 1)`); the last simple root is then the long one. Let `Q` be a
Weyl-invariant quadratic form on `Y` with `Q = 1` at the coroot of the long simple root. Then
over every field `k`:

* for odd `n`, the dual group of the cover of degree `n`, with its pinning
  `modifiedDualPinning P Q n hn hQ b k`, is isomorphic as a pinned group
  (`SplitPinning.Iso`) to the dual group of the cover of degree one,
  `modifiedDualPinning P Q 1 Nat.one_pos hQ b k`;
* for even `n`, it is isomorphic as a pinned group to the split symplectic group
  `SymplecticMatrix.groupScheme (Fin (r + 1)) (CommRingCat.of k)`, that is `Sp_{2r+2}` over
  `k`, with one of its pinnings.

## Proof

The proof combines three results stated in `Langlands.Covering.Dual.CoverDualInstances` with
the published split pinning of the symplectic group and the classification of simply connected
based root data by their Cartan matrix.

1. **The modified root datum.** `SymplecticCoverDualStatement` gives, for odd `n`, an
   equivalence `P ≃ modifiedRootDatum P Q n hn hQ` and, for even `n`, an equivalence
   `modifiedRootDatum P Q n hn hQ ≃ P.flip`, both the identity on root indices.
2. **Odd `n`.** `ModifiedDualGroupOfEquivStatement` turns the first equivalence into a pinned
   isomorphism of `modifiedDualPinning P Q n hn hQ b k` with
   `modifiedDualPinning P Q 1 Nat.one_pos hQ b k`.
3. **A pinning of `Sp_{2r+2}` with root datum `P`** (`exists_symplecticPinning_rootDatumEquiv`).
   `SymplecticMatrix.TypeCPinning.exists_splitPinning (r + 1) k` gives a split pinning `p` of
   `Sp_{2r+2}` over `k` whose coroots span the cocharacter lattice, with a numbering
   `e' : p.base.support ≃ Fin (r + 1)` of its simple indices for which the simple pairings form
   `C_{r+1}`. The bijection `e.trans e'.symm : b.support ≃ p.base.support` therefore preserves
   all simple pairings, both sides being `C_{r+1}(e i, e j)`. Since both data are reduced with
   spanning coroots, `Langlands.LinearAlgebra.corootSpanCartanEquiv` gives
   `g : RootPairing.Equiv P p.rootDatum` extending this bijection on `b.support`. So
   `g.indexEquiv` sends `b.support` into `p.base.support`; conversely, if `g.indexEquiv i` is a
   simple index of `p`, it is the image under `g.indexEquiv` of the simple index of `b`
   corresponding to it under the bijection, and injectivity of `g.indexEquiv` puts `i` in
   `b.support`. Hence `i ∈ b.support ↔ g.indexEquiv i ∈ p.base.support` for every `i`.
4. **Even `n`.** `ModifiedDualGroupOfFlipEquivStatement`, applied to the second equivalence of
   step 1, the pinning `p` and the equivalence `g` of step 3, gives a pinned isomorphism of
   `modifiedDualPinning P Q n hn hQ b k` with `p`.

Steps 1, 2 and 4 are assembled in `symplecticCoverDualGroup_of_statements`, which derives
`SymplecticCoverDualGroupStatement` from the three statements used in steps 1, 2 and 4.
`symplecticCoverDualGroup` applies it to the Library theorems proving them:
`Langlands.Covering.Dual.symplecticCoverDual` (module
`Langlands.Covering.Dual.SymplecticCoverDualProof`),
`Langlands.Covering.Dual.modifiedDualGroupOfEquiv` (module
`Langlands.Covering.Dual.ModifiedDualGroupOfEquivProof`) and
`Langlands.Covering.Dual.modifiedDualGroupOfFlipEquiv` (module
`Langlands.Covering.Dual.ModifiedDualGroupOfFlipEquivProof`).

## Sources

* Martin H. Weissman, *Split metaplectic groups and their L-groups*, J. reine angew. Math. 696
  (2014), 89–141: §1.3, Construction 1.3, printed pp. 94–95, for the modified root datum;
  §1.4 and Construction 1.6, printed pp. 95–97, for the dual group; §4.3, printed p. 126, and
  Table 1, printed p. 133, for the metaplectic double cover of `Sp_{2n}`, whose dual group is
  `Sp_{2n}`.
* Wee Teck Gan and Fan Gao, *The Langlands–Weissman program for Brylinski–Deligne extensions*,
  Astérisque 398 (2018), 187–275: §5.1, printed pp. 212–213, for the modified root datum and the
  dual group; §16.1.2, printed p. 265, for the case `C_r` with `Q = 1` at the short simple
  coroot.
