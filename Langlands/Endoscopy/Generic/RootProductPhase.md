# Phases of restricted root products

`RootProductPhaseStatement` concerns the [root charts](RootProductDescent.md)
over a field $F$ of characteristic zero. Suppose that the metric on the
chart field $K$ is proper, so every closed ball is compact. The continuous
character $\chi$ has finite image. There is a positive integer $n$ such
that for every $v\in K^\times$,
$$
\chi(v)^n=1,\qquad |\chi(v)|=1.
$$
Here $n$ can depend on the chart. The symmetry under a field automorphism
fixing $F$ is essential to the argument. It puts every square of a base
scalar in the kernel. In particular the kernel contains a scalar of norm
greater than one, whose integral powers move any nonzero point into a
fixed compact annulus. Local constancy then gives the finiteness assertion.

For a finite [root product](../SimultaneousTransfer/Bifactor.md) $R$,
assume properness for every chart of a coordinate system $M$.
`RootCoordinates.Compatible` asks for an $F$-algebra embedding of each
term field into the chart field that pulls the chart character back to
the term character. Under this condition $|\Delta_{II}(R)|=1$. Moreover,
for any proof $h$ of regularity of the leading arguments,
$|M.\mathrm{product}(h)|=1$ even without compatibility. Both assertions
follow by taking finite products. No smallness or exponential formula
for the root norms is needed. The statement concerns only the root
terms of a transfer factor.
