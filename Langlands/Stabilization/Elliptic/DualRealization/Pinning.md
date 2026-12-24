# Galois pinning data with base-preserving Galois action

Let $k$ be a field, $\bar k$ an algebraic closure (`AlgebraicClosure k`), and $G$ an affine $k$-group of locally finite type.

## Main results

- `isSplitTorus_algebraicClosure`: a $k$-torus splits over $\bar k$. The Library's `torusFiniteGaloisSplitting` gives a finite Galois splitting field $K/k$. It embeds into $\bar k$ over $k$ (`IsAlgClosed.lift`), and split tori stay split under base change.
- `exists_basedPinning`: if $G$ is quasi-split (`IsQuasiSplit`), there is Galois pinning data `d : GaloisPinningData k (AlgebraicClosure k) G` whose torus is a maximal $k$-torus of $G$, and whose ordinary Galois action on the root datum preserves the chosen base, i.e. `d.galoisAction σ ∈ d.toSplitPinning.basedRootDatumAut` for every $\sigma$.
- `choiceOfTorus`: a `Choice k G` in the sense of the algebraic fundamental group (module `Langlands.GroupScheme.AlgebraicFundamentalGroup`) whose maximal torus and inclusion are a prescribed maximal torus $T\to G$. The derived subgroup and its simply connected cover come from `simplyConnectedDerivedCoverExistence`.

## Proof of `exists_basedPinning`

Quasi-splitness gives a Borel subgroup $B$ of $G$ defined over $k$ (`IsQuasiSplit.exists_isGeometricBorelSubgroup`), and $B$ contains a maximal $k$-torus $T$ of $G$ (`exists_isMaximalTorus_comp_of_isGeometricBorel`). Over $\bar k$, $T$ is split, and $G_{\bar k}$ is connected reductive with the maximal torus $T_{\bar k}$. Take a reduced root datum $P$ of $(G_{\bar k},T_{\bar k})$ from `rootDatumExistence`. The Borel subgroup $B_{\bar k}$ is represented by a regular cocharacter $\nu$ (`regularCocharacterBorel`). The base is the base of $P$ determined by $\nu$ (`IsRootDatumOf.regularCocharacterBase`), and its positive roots are exactly the roots of $T_{\bar k}$ in $B_{\bar k}$. Root vectors come from `RootPinning.ofSplitMaximalTorus`. Since $B$ is defined over $k$, the set of roots in $B_{\bar k}$ is Galois stable. So the Galois action on root indices preserves the set of simple roots (`IsRootDatumOf.galoisRootIndexEquiv_mem_support_iff`).

This is the standard construction of a quasi-split pinning: a Borel pair defined over $k$ determines a Galois-stable base (Conrad, *Reductive group schemes* (2014), Proposition 7.2.11 and the discussion of the $*$-action on p. 256).
