# Recovering the tempered occurrence from the assigned Aubert row

`starSwap` proves [StarSwapStatement](StarSwap.md). Given a realized inducing occurrence and an assigned Aubert row, it constructs a [JacquetSwap](JacquetSwap.md) whose tempered occurrence lies at `A.swap.original` and whose dual has the inducing model $\pi_0$. The proof uses two bijections. The block bijection comes from the traces, while the packet bijection comes from the assignment.

## Matching the blocks with multiplicity

Let $M$ and $N$ be the block multisets at the residual and original keys, respectively. Write $\chi_b$ for the trace of block $b$ and $s$ for the permutation in `StarExchange`. Choose representatives $\rho$ and $\sigma$ from the two `Presents` hypotheses. The row identifies the class of $\rho$ with that of $\sigma$ after exchanging the Deligne and Arthur factors. `comparison` obtains a conjugating matrix from this quotient equality. Cyclicity of trace (`trace_eq`), the two presentations and `StarExchange.trace` give

$$
\sum_{b\in N}\chi_b(w,a,z)
=\operatorname{tr}\sigma(w,a,z)
=\operatorname{tr}\rho(w,z,a)
=\sum_{b\in M}\chi_{s(b)}(w,a,z).
$$

For a multiset $S$, `coeff` sums one finitely supported unit vector per occurrence. Its entry at $b$ is the multiplicity of $b$ in $S$, viewed in $\mathbb C$. The corresponding linear combination of the $\chi_b$ evaluates to the trace sum. Thus the assumed linear independence gives equality of the coefficient vectors, and `blocks_eq` yields $N=\operatorname{map}(s,M)$.

The realization gives an empty bad part at the residual key. Since $s$ preserves good type and the keys have the same group, every block in $N$ is good. Any member of the original bad part would occur in $N$ and violate its defining type condition. Removing both empty bad parts leaves two finite families with equal multiplicities for each block. `match_indices` chooses an equivalence on each fiber and combines them into a bijection of block occurrences, including repetitions.

## Selecting the packet occurrence

The `reads` and `weil` fields of `StarExchange` identify the label and length of each matched block. Its `component` field identifies their generator classes under the quotient isomorphism. These facts, the original row and duality, the assignment and the supplied infinitesimal data give the witness `D`.

`D.occ` takes the inverse image of `T.inducingOcc` under the assignment's equivalence of packet occurrences. Injectivity of the table's group index identifies the two groups. At this inverse image the assignment says that the residual label is the dual of the transported tempered label. `dual_model` eliminates the group and label equalities to obtain the heterogeneous equality of representation models. This argument needs no uniqueness of an occurrence with a given label.

For this witness, `JacquetSwap.param` gives `TableOcc.param L D.occ = X.φ₀`. If all lengths over any one Weil label have the same parity, `JacquetSwap.values` gives, for $(b,n)\in\phi_0$,

$$
p_0(b,n)=\operatorname{correction}(\phi_0,b,n)\,\texttt{TableOcc.gen}(L,D.\mathrm{occ},b,n).
$$

The correction is $1$ for even $n$ and $-(-1)^{m_b}$ for odd $n$, where $m_b$ counts all blocks over $b$ with multiplicity. The common parity hypothesis enters this application of `values` only.

This comparison supplies the packet data for the use of the tempered representation before Lemma 7.2.3 in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §7.2, p. 125. The correction is the ratio in Lemma 7.1.2, §7.1, p. 120. The source is `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
