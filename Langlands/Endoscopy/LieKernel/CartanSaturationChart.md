# Volume in transverse coordinates for the adjoint action

`CartanSaturation.ChartStatement` is an internal geometric lemma for the volume estimate in
`CartanSaturationStatement`. Let $L$ be any finite-dimensional Lie algebra over a nonarchimedean local
field $F$ of characteristic zero, and let $T$ be a linear subspace. Write $S(B)$ for the saturation
of a subset $B$ of $T$ by Lie automorphisms fixing the centre pointwise. An admissible $B$ is open
in $T$, has constant positive half-discriminant and satisfies $\ker(\operatorname{ad} y)=T$ throughout.
The first assertion is that $S(B)$ is open in $L$ for every admissible $B$.

Fix $z\in L$ and a decomposition $L=P\oplus W$ with $P\subseteq [z,L]$. Equip $L$ and $W$ with
arbitrary additive Haar measures $\mu$ and $\sigma$. The second assertion gives an arbitrarily
small compact open neighbourhood $V$ of zero in $W$ and a positive constant $c$. For every compact
$D\subseteq V$ there is a compact $K$ in the saturation of $z+D$, a neighbourhood of $z$ whenever
$D$ is a neighbourhood of zero, such that for every admissible $B$,
$$
\mu(K\cap S(B))=c\,\sigma\{w\in D\mid z+w\in S(B)\}.
$$

This formulation comes from using the additive change of variables formula in a product of orbit
and transverse coordinates. Taking $P=[z,L]$ gives `CartanSaturation.SliceChart`. The extra
flexibility allows $W$ to be the centralizer of a semisimple part of $z$ in descent.
