# Root-datum equivalences from coroot- and Weyl-compatible coweight isomorphisms

Let $P=(M,N,\{\alpha_i\},\{\alpha_i^\vee\})$ and $P'$ be root data over $\mathbb Z$ (Mathlib's `RootDatum`) with finitely many roots. Here $M$ is the weight lattice and $N$ the coweight lattice. Mathlib's `RootPairing.Equiv P P'` has a covariant weight map $M\to M'$ and a contravariant coweight map $N'\to N$.

## Main results

- `isOfFinOrder_coweightEquiv`: an element of the Weyl group of $P'$ acts on the coweights with finite order. The Weyl group is finite (`Langlands.Ngo.finite_weylGroup`).
- `transposeWeight`: for $\ell:N\simeq N'$, the weight isomorphism $M\simeq M'$ that is transpose to $\ell^{-1}$ under the perfect pairings, so that $\langle\varphi(m),n'\rangle'=\langle m,\ell^{-1}n'\rangle$ (`toLinearMap_transposeWeight`).
- `exists_rootPairingEquiv_of_coroot_weyl`: let $\ell:N\simeq N'$ carry the set of coroots of $P$ onto that of $P'$. Suppose that for each $i$ some element $w$ of the Weyl group of $P'$ satisfies $w\,\ell=\ell\,s_{\alpha_i^\vee}$ on $N$. Then there is an equivalence $f:P\to P'$ whose coweight map is $\ell^{-1}$.

## Proof of `exists_rootPairingEquiv_of_coroot_weyl`

The coroot condition gives a bijection $e$ of root indices with $\alpha'^\vee_{e(i)}=\ell(\alpha_i^\vee)$. Let $\varphi$ be `transposeWeight P P' ℓ`. It remains to show $\varphi(\alpha_i)=\alpha'_{e(i)}$. Both are linear forms on $N'$ that take the value $2$ at $\alpha'^\vee_{e(i)}$. The reflection of $N'$ that each of them defines with $\alpha'^\vee_{e(i)}$ is $w$, resp. $s_{\alpha'^\vee_{e(i)}}$. The composite $w\,s_{\alpha'^\vee_{e(i)}}$ lies in the Weyl group, so it has finite order. By `Langlands.LinearAlgebra.eq_functional_of_finiteOrder_reflections`, the two forms agree. The equivalence $f$ is then assembled from $\varphi$, $\ell^{-1}$ and $e$.

The key step is the standard uniqueness of reflections: a root is determined by its coroot once the reflection it defines is known up to an element of finite order.
