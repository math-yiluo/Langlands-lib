# Shortening on a packet table

`StarJacquetCutStatement` is an internal step in applying the full-multiplicity
derivative of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical
groups*, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
Theorem C.4.3 and Lemma 7.1.3.

Start with a tempered good-parity packet occurrence and a label $(\rho,d)$
with $d\ge 2$. Suppose a tempered good-parity key $y$ in the same family
realizes `lowerBlocks` for this label. Thus all $n$ occurrences of the label
are replaced by $(\rho,d-2)$, with deletion for $d=2$. The two keys have
`TemperedBlockLabels` in the same Weil basis. Assume `BlockTraceCatalog`,
`TableJacquetData.Tower` and equality of the chosen GL rank $m$ for $\rho$
with the dimension of its Weil basis class.

There is a `TableShortening` to $y$, keeping track of individual occurrences
through the change of labels. The standard degree drops by $2mn$. Every
chain of $n$ selected Levi steps for $\rho$ ends at the group of $y$.
This is conditional on a realization of the lowered multiset. It neither
asserts existence of a chain nor requires a nonzero derivative.
