# Ambient ideals of closed subschemes in a finite family

For a family $X\to S$ and an ideal sheaf $J$ on $X$, `DivisorParameter X J`
classifies ideals $I$ on $X_T$ containing $J\mathcal O_{X_T}$ such that
$V(I)\to T$ is flat and locally of finite presentation. The parameter
itself is separated, quasi-compact and locally of finite presentation over
$S$. Classification means that a unique map from $T$ over $S$ induces the
given ideal from the universal one. The tests include arbitrary schemes
$T\to S$.

`exists_divisorParameter` constructs this parameter when $S=\operatorname{Spec} R$
and $V(J)\to S$ is finite, flat and locally of finite presentation. The
construction applies in particular to a finite relative Cartier divisor.
The general statement needs no Cartier hypothesis.

This is a reformulation of `finiteFlatSubschemeParameter` using the
correspondence of ideals under a closed immersion $i:Y\to X$. Mapping an
ideal on $Y$ into $X$ takes the kernel of the composite immersion. The
source is isomorphic to the resulting image, so flatness and local finite
presentation over the base transfer together. Pulling this ideal back to
$Y$ recovers the original ideal. Conversely, an ideal containing the
kernel of $i$ defines a subscheme factoring through $Y$, which gives the
reverse identity in `map_comap_closed`.

On each test scheme the kernel of $i_T$ is the extension of the kernel
of $i$. The maps $i_T$ commute with change of test scheme. Hence equality
of ambient ideals after base change can be tested by pulling them back to
$Y_T$, as proved in `map_testMap`. Applying this equivalence to the
universal closed subscheme on $Y=V(J)$ transfers both existence and
uniqueness of classifying maps. Quasi-compactness follows from
`parameter_quasiCompact` in `CompactParameter`.
