# Proof of lower-degree induction in the preliminary comparison

`heckeInduction` proves [HeckeInductionStatement](HeckeInduction.md). This is the induction step for the proper terms in Arthur, *The endoscopic classification of representations*, §3.4, pp. 146–150 (proof of Corollary 3.4.3 and the first step of Proposition 3.4.1), and in Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, Proposition 4.3.4, pp. 95–97. The proof takes `HeckeBlocksStatement`, the induction hypothesis `R.Below N` and separation `P.Separates` as hypotheses. All the analytic and arithmetic content is in these hypotheses. What remains is bookkeeping with formal sums and an argument by contradiction.

## Relabelling preserves degree and duality

A `HeckeRelabel` $\tau$ replaces the cuspidal label of each block by its image under a bijection of the classes of the same rank. It keeps the rank $m$ and the Arthur dimension $n$.

- `HeckeRelabel.degree_act`: $\deg(\tau s)=\deg s$. After `Multiset.map_map`, both sides sum $m\cdot n$ over the blocks of $s$, since a relabelled block has the same $m$ and $n$ as the original block.
- `HeckeRelabel.dual_act`: $(\tau s)^\vee=\tau(s^\vee)$. After `Multiset.map_map` on both sides it suffices to compare one block. The two results are $\langle m, \tau(\pi)^\vee, n\rangle$ and $\langle m, \tau(\pi^\vee), n\rangle$, and these agree by the field `duality` of $\tau$.
- `HeckeRelabel.selfDual_act`: if $s^\vee=s$, then $(\tau s)^\vee=\tau(s^\vee)=\tau s$.

## Lower labels

Fix a `HeckeLower` $L$: a member $G$ of the family in degree $n<N$, a radius $t\ge 0$, a class $c$ and a relabelling $\tau$.

- `HeckeLower.occurs`: if $L$ is usable, that is, `L.Stable ∨ L.Discrete` holds, then `L.G.P.Occurs L.t L.c`. Suppose not. Since $n<N$, `R.Below N` gives `Supported` and `Exhaustive` for $G$. If $L$ is stable, a symmetric test has nonzero stable component at $(t,c)$, but `Supported` at $t\ge0$ outside the image says that this component vanishes. If $L$ is discrete, the discrete fibre at $(t,c)$ is nonempty, but `Exhaustive` says it is empty.
- `HeckeLower.summands_nonempty`: if $L$ is usable, an occurring parameter $\psi$ with $t(\psi)=t$ and $c(\psi)=c$ gives the element $\tau(\psi)$ of `L.summands`.
- `HeckeLower.of_mem_summands`: every element $s=\tau(\psi)$ of `L.summands` has $\deg s=\deg\psi=n$, because $\psi$ has degree $n$ and by `degree_act`. It is self-dual by `selfDual_act`, because $\psi$ is self-dual.

These two lemmas give the first conclusion of the statement.

## The two proper sources

- Product. A `ProductSource` gives stable lower labels $L$ and $M$ with $n_L+n_M=N$, and the local comparison `P.Reads` for every pair of transported parameters. By `summands_nonempty`, pick $s$ in `L.summands` and $r$ in `M.summands`. By `of_mem_summands`, $\deg s = n_L$ and $\deg r = n_M$, and both are self-dual. The degrees are positive by the field `positive` of the lower parameters `L.G.P` and `M.G.P`. Their sum is $N$. The comparison for this pair completes `P.ProductBlocks t c s r`.
- Levi. A `LeviSource` gives $s$ with $\deg s>0$ and one of two cases. If $2\deg s=N$ and the comparison holds with residual part $0$, then `P.LeviBlocks t c s 0` holds: $\deg 0=0$ and $0^\vee=0$ by `Multiset.map_zero`. Otherwise there is a discrete lower label $L$ with $2\deg s+n_L=N$ and the comparison for every $r$ in `L.summands`. Pick such an $r$ with `summands_nonempty`. Then `of_mem_summands` gives $\deg r=n_L$ and self-duality of $r$, hence `P.LeviBlocks t c s r`.

## Outside the parameter image

Suppose `¬ P.Occurs t c`. The last clause of `HeckeBlocksStatement` for $P$, under `P.Separates`, says that no pair $s,r$ satisfies `ProductBlocks` or `LeviBlocks` at $(t,c)$. So, by the previous section, neither source holds at $(t,c)$.

For the selections, fix a level, a stage $X$, a `HeckeLevi` $H$, a joint datum $J$ and a class map $q$ with `H.Sources P R J q t c`. Let $a$ be in the fibre of $J$ over $(t,c)$ and let $j$ be a proper pair. By `Set.eq_empty_iff_forall_notMem`, it suffices to show that the selected set at $(a,j)$ has no element. An element would make the selection nonempty. Then `Sources` would give `P.LeviSource R t c`, which was just excluded. This proves `H.EmptyProper J (J.fibre (q ∘ classOf) t c)`.
