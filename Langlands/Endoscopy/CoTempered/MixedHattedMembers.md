# Members of the hatted auxiliary family

The module collects the facts about single blocks that the construction of the hatted auxiliary family of case (c) needs (Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §7.6, Lemma 7.6.2). The blocks are tensor blocks $\tau\boxtimes S_a\boxtimes S_b$ of an A-parameter of the Weil group of a $p$-adic field: $\tau$ a representation of the Weil–Deligne source that is trivial on the Deligne $\mathrm{SL}_2$, $S_a$ on the Deligne $\mathrm{SL}_2$, $S_b$ on the Arthur $\mathrm{SL}_2$. Three kinds of facts are proved:

* **parity**: the parity of a block is the product of the parity of $\tau$ with the parities $(-1)^{a-1}$ and $(-1)^{b-1}$ of $S_a$ and $S_b$, and an irreducible representation has only one parity;
* **constituents**: a matrix representation whose multiset `matrixConstituents` is a single class is irreducible, two such with the same class are equivalent, and a class carrying a form of some parity is fixed by the duality `MixedRank.dual`;
* **diagonal weights**: the constituents of the restriction of a block to the norm diagonal $w\mapsto(w,\mathrm{diag}(|w|^{1/2},|w|^{-1/2}),\mathrm{diag}(|w|^{1/2},|w|^{-1/2}))$ are the twists of the class of $\tau$ by the weights of the two $\mathrm{SL}_2$ factors.

## Statements

General facts:

* `sum_fin_of_eq_one`, `arthurEntry_of_eq_one`: a sum over `Fin a`, and the matrix entry `GlobalGL.arthurEntry a` of $S_a$, when $a=1$.
* `hasParity_congr`: `HasParity` depends on conjugation data only through the action and the square.
* `hasParity_action_iff`: for the conjugation data `((MainDiagram.weilAction lift).prodTrivial SL₂).prodTrivial SL₂` of a `StarFactors` on the A-source, `HasParity` is the parity for the conjugation data of the field `MixedSplit.Family.parity` (untwisted without a quadratic lift, `s.aData` with a lift `s`).
* `hasParity_swap`: for conjugation data acting on the Weil factor alone, `swapRep ψ` (the two copies of $\mathrm{SL}_2$ exchanged) has the parity of `ψ`.
* `continuous_of_constituents`, `isIrreducible_of_constituents`: if `matrixConstituents ρ = {b}`, the matrix object of `ρ` is continuous and irreducible.
* `weilConstituents_eq_sum`: the constituents of a continuous object are the classes of the graded pieces of its chosen composition series.
* `equiv_of_constituents`: two matrix representations with `matrixConstituents = {b}` are equivalent.
* `equiv_of_simConj`: simultaneously conjugate matrix representations are equivalent.
* `matrixConstituents_eq_of_equiv`: equivalent matrix representations have the same constituents.
* `even_iff_of_parity`: if `ρ` and `σ` both have the single constituent `b`, `ρ` has parity $\varepsilon(-1)^{n-1}$ and `σ` has parity $\varepsilon(-1)^{n'-1}$ with $n,n'>0$, then $n$ and $n'$ have the same parity.

Blocks of the GL part and of the realization:

* `simConj_swap_tensor`: if `ψ` satisfies `GlobalGL.TensorFormula m n φ ψ` (it is $\varphi\boxtimes S_n$) and $\varphi$ is trivial on the Deligne $\mathrm{SL}_2$, then `swapRep ψ` is conjugate to `arthurBlock φ n 1`, that is $\varphi\boxtimes S_n\boxtimes S_1$.
* `delta_trivial`, `simConj_swap_gl`: for a `StarFactors` with Deligne dimension $a=1$, the Weil–Deligne factor `δ` of the GL block is trivial on the Deligne $\mathrm{SL}_2$, and the swapped GL block is conjugate to `arthurBlock δ b 1`.
* `constituents_delta`: with $a=1$ and `matrixConstituents ρ = {b}`, the Weil restriction `wdWeil (artinNorm F E) δ` also has the single constituent `b`.
* `wdWeil_eq_comp`: for $\varphi$ trivial on the Deligne $\mathrm{SL}_2$, `wdWeil (artinNorm F E) φ` is the restriction of $\varphi$ to the Weil factor.
* `weil_parity`: if $\psi=\varphi\boxtimes S_n$ (`TensorFormula`), $\varphi$ is trivial on the Deligne $\mathrm{SL}_2$ and `ψ` has parity $\varepsilon$, then `wdWeil (artinNorm F E) φ` has parity $\varepsilon(-1)^{n-1}$.
* `dualBasis_stable`: the constituents of a continuous object equivalent to its dual are stable under `dualBasisEquiv`.
* `dual_fixed`: a matrix representation of the Weil group with the single constituent `b` and a form of some parity for `MainDiagram.weilAction lift` satisfies `MixedRank.dual lift b = b`.
* `arthurTensor τ a b`, `arthurIndex`, `arthurTensor_apply`, `arthurBlock_eq`: the tensor model $\tau\boxtimes S_a\boxtimes S_b$ as a homomorphism to $\mathrm{GL}_{h\cdot(a\cdot b)}$, and `arthurBlock τ a b` as its reindexing.
* `hasParity_arthurBlock`: if $\tau$ is trivial on the Deligne $\mathrm{SL}_2$, `wdWeil (artinNorm F E) τ` has parity $\eta$ for conjugation data `D`, and `A` is conjugate to `arthurBlock τ a b`, then `A` has parity $\eta\,(-1)^{a-1}(-1)^{b-1}$ for `(D.prodTrivial SL₂).prodTrivial SL₂`.

Weight strings:

* `dual_halfTwist`: `MixedRank.dual` sends the twist of a class by $|\cdot|^{k/2}$ to the twist of its dual by $|\cdot|^{-k/2}$.
* `weightString lift b hb d`: for a class `b` fixed by `MixedRank.dual lift`, the `Packet.WeightString` of length $d$ whose $j$-th entry is the twist of `b` by $|\cdot|^{(d-1-2j)/2}$; `weightString_middle`: for odd $d$ its middle is `{b}`.
* `weightClasses b d`: the multiset of these $d$ twists; `weightString_classes`: it is the multiset of classes of `weightString`; `weightClasses_eq_range`: the same sum over `Finset.range d`.
* `weightClasses_two`: the twists of `b` by the products of the weights $|\cdot|^{(a-1-2r)/2}$ of $S_a$ and $|\cdot|^{(1-2s)/2}$ of $S_2$ form `weightClasses b (a + 1) + weightClasses b (a - 1)`; this is $S_a\otimes S_2=S_{a+1}\oplus S_{a-1}$ on the diagonal torus.
* `mixed_classes`: if $\tau$ is trivial on the Deligne $\mathrm{SL}_2$, `wdWeil (artinNorm F E) τ` has the single constituent $b_0$ and `A` is conjugate to `arthurBlock τ a 2`, then `infinitesimalClasses (aClassOf A) = weightClasses b₀ (a + 1) + weightClasses b₀ (a - 1)`.

## Proof

**Parity.** `hasParity_swap` pulls the parity of `ψ` back along the automorphism of the A-source exchanging the two copies of $\mathrm{SL}_2$ (`HasParity.pullback`), which commutes with conjugation data acting on the Weil factor only. `weil_parity` applies `GlobalGL.TensorFormula.parity_first` and rewrites the Weil–Deligne restriction by `wdWeil_eq_comp`. `hasParity_arthurBlock` pulls back the parities of `wdWeil τ` (rewritten by `wdWeil_eq_comp`) and of $S_a$, $S_b$ (`GlobalGL.arthurHom_hasParity`, parity $(-1)^{n-1}$ of $S_n$) to the A-source, multiplies them with `HasParity.tensor` to obtain the parity of `arthurTensor τ a b`, and moves it to `A` along the equivalence given by `equiv_of_simConj` (`HasParity.pull`). `even_iff_of_parity` uses `equiv_of_constituents` and `HasParity.unique` for the irreducible `ρ` (`isIrreducible_of_constituents`): the two signs $\varepsilon(-1)^{n-1}$ and $\varepsilon(-1)^{n'-1}$ agree, so $(-1)^n=(-1)^{n'}$.

**Constituents.** `continuous_of_constituents` holds because `matrixConstituents` of a non-continuous object is zero. `isIrreducible_of_constituents` compares cardinalities in `weilConstituents_eq_sum`: the composition series has one factor, so the length (`repLength`) is one. `equiv_of_constituents` identifies both representations with `ExactCoefficients.representative b` through `weilConstituents_irreducible` and `ExactCoefficients.basisOf_eq_iff`. `equiv_of_simConj` builds the intertwiner from the conjugating matrix, reindexed by the given equivalence. `dualBasis_stable` shows that the coefficient vector of the object is fixed by `dualLatticeEquiv`, using that the class of the dual is the dual of the class (`ExactGrothendieckGroup.continuousDual_ofRepresentation`). In `dual_fixed`, without a quadratic lift the nondegenerate invariant form gives an equivalence of the object with its dual and `dualBasis_stable` applies; with a lift `s`, `s.pairingEquiv` and `s.weilConstituents_stable` give the same for the conjugate dual. In both cases the image of `{b}` is `{b}`.

**The GL block.** `simConj_swap_tensor` uses the identity matrix and the equivalence $(\mathrm{Fin}\,m\times\mathrm{Fin}\,n)\times\mathrm{Fin}\,1\simeq\mathrm{Fin}(mn)$; the entries agree by `TensorFormula`, the triviality of $\varphi$ on the Deligne $\mathrm{SL}_2$ and `TensorBlocks.arthurEntry_one`. `delta_trivial` computes the entries of `δ` by the field `StarFactors.deligne` and `arthurEntry_of_eq_one`. `constituents_delta` applies `matrixConstituents_tensor` to the entry formula of `wdWeil δ` obtained from `StarFactors.deligne` and `arthurEntry_diagonal`; with $a=1$ the only weight is trivial.

**Diagonal weights.** `weightClasses_two` writes the double sum as $\sum_{r<a}(f(r)+f(r+1))$ with $f(r)$ the twist by $|\cdot|^{(a-2r)/2}$, and splits $\sum_{r\le a}f(r)$ and $\sum_{r<a-1}f(r+1)$ off. In `mixed_classes`, `A` restricted to the norm diagonal is conjugate to `arthurTensor τ a 2` composed with the diagonal embedding, hence equivalent to it and with the same constituents (`matrixConstituents_eq_of_equiv`). Its entries are those of `wdWeil τ` times the diagonal matrix of the products of the weights of $S_a$ and $S_2$ (`arthurTensor_apply`, `arthurEntry_diagonal`), so `matrixConstituents_tensor` gives the twists of $b_0$ by these products, which `weightClasses_two` regroups.
