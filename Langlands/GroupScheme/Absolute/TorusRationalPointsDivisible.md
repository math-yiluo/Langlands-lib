# Positive powers on the points of a torus

`Langlands.GroupScheme.torusRationalPointsDivisible` proves
`TorusRationalPointsDivisibleStatement` by the coordinate description of a
split torus. A torus $S$ over an algebraically closed field $k$ is split
by the finite Galois splitting theorem. Composing `rationalCoeffEquiv`
with `TorusH1.split_coordinates` identifies $S(k)$ multiplicatively with
a finite product of copies of $k^\times$.

For $n>0$, choose an $n$-th root of each coordinate in $k$. Each root is
nonzero because its power is a unit. Transporting this tuple back gives
surjectivity of the power map. For the kernel, `TorusH1.finite_roots`
applied to the identity bounds the fibre by a finite product of sets of
roots of $X^n-1$. This also covers positive characteristic, where the
roots may have multiplicities.
