# Jacquet operators from finite composition series

`StarJacquetActionStatement` is an internal construction of the operators
in the packet table for the derivatives of Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets
of classical groups*, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
Definition C.2.1 and §§7.2–7.6.

Start with `TableJacquetData`, including the actual parabolics, Levi
identifications and GL segment models. The `Tower` hypothesis says that
at each group and each GL rank $m$ there is at most one residual group
with a chosen Levi. Such a step stays in the same family and reduces
the standard degree by $2m$. Assume `FiniteSeries` for each chosen Levi,
meaning that the normalized Jacquet module of each irreducible model
has a finite composition series. Also assume the segment models are nonzero.

There exist natural-linear operators on the free module of table
irreducibles satisfying `TableJacquetData.Actual`. Each coefficient counts
the Jordan–Hölder multiplicity of the indicated external tensor product,
with zero at groups lacking a chosen Levi. Each step preserves degree
parity. If a group can be reached in $n$ successive steps at one fixed
label, it is the unique possible endpoint, and the degree drop is $2nm$
where $m$ is the label's rank. No nonvanishing of the corresponding
power is asserted.
