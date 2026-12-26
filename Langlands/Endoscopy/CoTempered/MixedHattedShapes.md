# Presentations of the associated L-parameters of tensor blocks

The module computes the associated L-parameter of three kinds of A-parameters built from tensor blocks $\tau\boxtimes S_a\boxtimes S_b$ (Weil representation $\tau$, Deligne factor $S_a$, Arthur factor $S_b$). In each case it gives a presentation `InitialFamilyShape`: up to conjugation, the associated L-parameter is a block-diagonal sum of blocks $\rho(b_k)\,|\cdot|^{c_k/2}\boxtimes S_{d_k}$, and the multiset of triples $(b_k, c_k, d_k)$ is named.

Recall that the associated L-parameter $\phi_\psi$ of an A-parameter $\psi$ is $\phi_\psi(w,x)=\psi\bigl(w,x,\mathrm{diag}(|w|^{1/2},|w|^{-1/2})\bigr)$. The Arthur factor $S_b$ restricted to this diagonal torus is the sum of the characters $|\cdot|^{(b-1-2j)/2}$ for $0\le j<b$. This is the computation behind the Library theorem `Parameter.arthurBlocks`, on which the module builds.

The three presentations are the ones needed in case (c) of the construction of the hatted auxiliary family (Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §7.6, Lemma 7.6.2). They give the first three conclusions of `MixedHattedStatement`, for the A-parameters `diagonalA A` and `swapRep A` of a mixed block $A\simeq\rho_1\boxtimes S_{d-1}\boxtimes S_2$ and for the smaller A-parameter of the gamma expansion.

## Statements

* `tripleStrings (b, a, c)` is the multiset of the $c$ triples $(b,\ c-1-2j,\ a)$, $0\le j<c$. These are the blocks of the associated L-parameter of $\rho(b)\boxtimes S_a\boxtimes S_c$.
* `shape_of_arthurBlocks`: if $\psi$ is conjugate to the block-diagonal sum of the blocks `arthurBlock (ρ (b i)) (a i) (c i)`, that is $\rho(b_i)\boxtimes S_{a_i}\boxtimes S_{c_i}$, then `associatedArtinRep ψ` has a presentation on the union of the `tripleStrings (b i, a i, c i)`.
* `bind_tripleStrings_one`: for Deligne length $a=1$, the union of the `tripleStrings` of the triples $(b,1,c)$, $(b,c)\in\varphi$, is `initialStrings φ`.
* `initialStrings_filter_pos`: blocks of length zero contribute nothing to `initialStrings`.
* `arthur_shape` (the `arthur` presentation): if the triples $(b_i,a_i,c_i)$ of the blocks of $\psi$ are those $(b,1,c)$ for $(b,c)\in\varphi$ with $c>0$, together with one triple $(c_0,2,l)$, then `associatedArtinRep ψ` has a presentation on `initialStrings φ + MixedGamma.mixedStrings c₀ l`.
* `swapCoords` exchanges the Deligne and Arthur coordinates of the index set of a tensor block.
* `simConj_swapRep`: if $A$ is conjugate to $\tau\boxtimes S_a\boxtimes S_b$, then `swapRep A`, the A-parameter with its two $\mathrm{SL}_2$ factors exchanged, is conjugate to $\tau\boxtimes S_b\boxtimes S_a$.
* `simConj_single` writes a conjugacy to a single block as a conjugacy to a block-diagonal sum over `Fin 1`.
* `swap_shape` (the `swap` presentation): if $A$ is conjugate to $\rho(c_0)\boxtimes S_l\boxtimes S_2$, then `associatedArtinRep (swapRep A)` has a presentation on `MixedGamma.mixedStrings c₀ l`, the $l$ triples $(c_0,\ l-1-2j,\ 2)$.
* `diagIndex` and `diagTwist`: the index set $\mathrm{Fin}(ab)$ of the blocks of the diagonal restriction of $\tau\boxtimes S_a\boxtimes S_b$, with the doubled twist $(a-1-2j)+(b-1-2k)$ of the block $(j,k)$.
* `diagonal_family`: if $A$ is conjugate to $\tau\boxtimes S_a\boxtimes S_b$, then `associatedArtinRep (diagonalA A)` is conjugate to `blockFamily` with the $ab$ blocks $\tau\,|\cdot|^{((a-1-2j)+(b-1-2k))/2}$ of Deligne length one.
* `univ_prod_two_map` splits a multiset indexed by $\mathrm{Fin}\,a\times\mathrm{Fin}\,2$ into its two halves.
* `diag_strings`: the doubled twists $(n-2j)+(1-2k)$, $j\le n$, $k<2$, form the multiset `initialStrings {(c₀, n+2), (c₀, n)}`. This is the decomposition $S_{n+1}\otimes S_2=S_{n+2}\oplus S_n$ seen on the diagonal torus.
* `diagonal_shape` (the `diagonal` presentation): if $2\le d$ and $A$ is conjugate to $\rho(c_0)\boxtimes S_{d-1}\boxtimes S_2$, then `associatedArtinRep (diagonalA A)` has a presentation on `initialStrings ({(c₀, d)} + {(c₀, d - 2)})`.

## Proof

For `shape_of_arthurBlocks`, `Parameter.arthurBlocks` conjugates `associatedArtinRep ψ` to the block-diagonal sum of the blocks $\rho(b_i)\,|\cdot|^{(c_i-1-2j)/2}\boxtimes S_{a_i}$, indexed by the pairs $(i,j)$ with $j<c_i$, listed through an enumeration of this sigma type. The multiset of their triples is regrouped over $i$ by `Finset.univ_sigma_univ` and `Multiset.bind_map`.

`arthur_shape` rewrites the multiset of triples by the hypothesis and uses `bind_tripleStrings_one` and `initialStrings_filter_pos`. For `initialStrings_filter_pos`, split $\varphi$ into the elements with $c>0$ and those with $c=0$; the latter have empty index sets $\mathrm{Fin}\,0$.

For `simConj_swapRep`, the conjugating matrix is unchanged and the index bijection is composed with `swapCoords`. The two `arthurBlock` entries $\tau_{xy}\,(S_a)_{jj'}\,(S_b)_{kk'}$ agree after exchanging the factors. `swap_shape` then applies `shape_of_arthurBlocks` with the single block $(c_0, 2, l)$.

For `diagonal_family`, evaluate the conjugacy of $A$ at $\bigl(w,\ \mathrm{diag}(|w|^{1/2},|w|^{-1/2}),\ \mathrm{diag}(|w|^{1/2},|w|^{-1/2})\bigr)$; by `diagonalA_apply` this is the value of `associatedArtinRep (diagonalA A)` at $(w,x)$. On the diagonal torus, `ArthurBlocks.arthurEntry_diagonal` makes $S_a$ and $S_b$ diagonal with entries $|w|^{(a-1-2j)/2}$ and $|w|^{(b-1-2k)/2}$. The entry of `arthurBlock` at $((i,j,k),(i',j',k'))$ is therefore $\tau(w)_{ii'}\,|w|^{((a-1-2j)+(b-1-2k))/2}$ if $(j,k)=(j',k')$, and $0$ otherwise. This is the entry of `blockFamily` at the indices $(\text{finProdFinEquiv}(j,k),(i,0))$ and $(\text{finProdFinEquiv}(j',k'),(i',0))$, by the entries of `Matrix.blockDiagonal'` and `TensorBlocks.arthurEntry_one` ($S_1=1$).

For `diag_strings`, `univ_prod_two_map` splits the doubled twists over $k\in\{0,1\}$ into the strings $n+1-2j$ and $n-1-2j$ for $j\le n$. The first is the string of $S_{n+2}$ without its last element $-n-1$; the second is the string of $S_n$ followed by $-n-1$ (`List.ofFn_succ'`). Moving this element across gives the two strings of `initialStrings {(c₀, n+2), (c₀, n)}`. `diagonal_shape` combines `diagonal_family` at $a=d-1$, $b=2$ with `diag_strings` at $n=d-2$.
