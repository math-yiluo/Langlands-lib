# The shape `φ₀ ⊠ S₂` of a mixed tensor block

`MixedBlockShapeStatement` says that a tensor block $\tau\boxtimes S_a\boxtimes S_2$, with $\tau$ irreducible on the Weil group and trivial on the Deligne $\mathrm{SL}_2$, has the shape `MixedOperators.Shape` of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups* (arXiv:2410.13504v3), Proposition 4.5.2 (pp. 94–96), with $\phi_0 = \tau\boxtimes S_a$. The file states the result and does not prove it.

## Use in the source

Proposition 4.5.2 and Corollary 4.5.3 apply to an A-parameter $\psi = \phi_1\boxtimes S_1\oplus\phi_2\boxtimes S_2$. The proof of Proposition 4.5.2 chooses an irreducible subrepresentation $\phi_0\subset\phi_2$ and splits off the block $\psi_0 = \phi_0\boxtimes S_2$. In the proof of Lemma 7.6.2 the corollary is applied to $\widehat\psi'$, whose only block that is not tempered is $\rho_1\boxtimes S_{2x}\boxtimes S_2$; there $\phi_0 = \rho_1\boxtimes S_{2x}$, an irreducible tempered representation of $W_E\times\mathrm{SL}_2(\mathbb C)$. `MixedBlockShapeStatement` is this fact for one block. It is the hypothesis `hshape` of `MixedSplitInput.normalizations` and of `MixedSplitInput.FactorInput.operators`.

## Statement

The data are a $p$-adic field `F`, an extension `E`, an L-representation `τ` of dimension `h` of the common Weil group `weilSubgroup F E`, and `b : IrreducibleBasis (weilSubgroup F E)`. Assume:

- `τ.val (1, y) = 1` for every `y : SL₂`: `τ` is trivial on the Deligne `SL₂`;
- `matrixConstituents (wdWeil (artinNorm F E) τ) = {b}`: the Weil representation of `τ` has exactly one irreducible constituent, counted with multiplicity, so it is irreducible;
- `A` is an A-representation of some degree `n` on the same Weil group, and `A` is simultaneously conjugate (`SimConj`) to `arthurBlock τ a 2` for some `a : ℕ+`.

Then `MixedOperators.Shape A` is nonempty. A shape consists of a positive degree `e`, an A-representation `base` of degree `e` that is tempered (`TemperedA`) and irreducible (the only subspaces of `Fin e → ℂ` stable under all `base.val g` are `⊥` and `⊤`), and the trace identity
$$\operatorname{tr} A((w,b),c) = \operatorname{tr}\mathrm{base}((w,b),c)\cdot\operatorname{tr}\mathrm{plane}((w,b),c)$$
at every element, where `plane` is `Index.planeRep (weilSubgroup F E) true`, the standard representation of the Arthur `SL₂`.

## Proof outline

The following argument shows that the statement holds.

- Take for `base` the block $\tau\boxtimes S_a\boxtimes S_1$, of degree `h * a`. The degree is positive since `τ` has a constituent and `a` is positive.
- Trace. `arthurBlock τ a 2` is the Kronecker product of the three factors, so its trace is the product of the trace of $\tau\boxtimes S_a$ and of $S_2$ on the Arthur factor. Simultaneous conjugacy preserves traces.
- Boundedness. Restricted to the Weil group, `A` is conjugate to `2a` copies of `τ`. The Weil image of `A` is bounded because `A` is an A-representation, so the Weil image of `τ` is bounded. Hence `base` is an A-representation and is tempered.
- Irreducibility. `τ` is irreducible on the Weil group and $S_a$ is irreducible on the Deligne `SL₂`. An outer tensor product of irreducible representations of two groups over `ℂ` is irreducible.
