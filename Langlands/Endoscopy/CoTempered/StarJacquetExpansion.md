# Projecting a Jacquet composition series

`TableJacquetData.Expansion D ρ X Z v` groups the simple factors of the normalized Jacquet module of $X$ at GL rank $\operatorname{rank}(\rho)$ into blocks. Each block $j$ consists of tensors of an irreducible GL representation $Z_j$ with a list of irreducible models on the residual group. The list, with repetitions, has vector $v_j$ in the whole table. The indexing of the simple factors is up to permutation. The unipotent radical is required to be a limit of compact subgroups. When no Levi at that rank exists, each $v_j$ must be zero.

`StarJacquetExpansionStatement` assumes the tower condition and an actual table Jacquet action. For an admissible finite-length $X$ with constituent vector $x$, a finite expansion as above and an irreducible selected factor $S=D.\mathrm{seg}(\rho,d)$, it gives

$$J_{\rho,d} x = \sum_{j\, :\, Z_j \simeq S} v_j.$$

The formula permits several blocks with the same GL class. The grouping keeps the entire composition series available before choosing $S$. This is an internal step for projecting the geometric lemma in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §7.5, pp. 131–132, and Appendix C, Theorem C.1.1 and Remark C.1.2, pp. 166–167. An expansion is input to this result.
