# Scaled minimal congruent depth for a split upper torus

`splitWeilTorusDepth` proves `SplitWeilTorusDepthStatement`. In the
specified tower let $K=F^{\mathrm{nr}}$, $L=l^{\mathrm{nr}}$ and
$j:U\simeq\operatorname{Res}_{L/K}T$. Write $E$ for the Weil point
equivalence. For $T$ split over $L$ and $r>0$, the conclusion is

$$
E\bigl(j(U(K)^{\mathrm{mc}}_r)\bigr)=T(L)^{\mathrm{mc}}_{er}.
$$

Here the right hand side uses the intrinsic minimal congruent filtration
for $l$. The lower torus $U$ may be nonsplit over $K$.

## Comparing geometric characters

`SplitWeilDepth.mem_extended_weil_iff` first works with a finite separable
extension $L/K$, a separably closed extension $\Omega/K$, an extension
$\Omega'/L$ and additive valuations $v,w$ on $\Omega,\Omega'$ respectively.
Suppose the bounds $r,s>0$ satisfy

$$
r\le v(\tau a)\quad\Longleftrightarrow\quad s\le w(\iota a)
$$

for every $K$-embedding $\tau:L\to\Omega$ and $a\in L$, where
$\iota:L\to\Omega'$ is the structure map.

Base change of $j$ followed by `AffineWeil.embeddingProductIso` presents
$U_\Omega$ as the product of the conjugate factors of $T$. The product
criterion in `SplitWeilTorusCharacters` reduces lower character congruence
to a test in every factor. For $x\in U(K)$ put $z=E(j(x))$.
Naturality of extension of rational points and `embedding_projection_extend`
identify the $\tau$-coordinate with the extension of $z$ along $\tau$.
By `mem_extended_of_split_iff`, the tests here and over $\Omega'$ both
range over the $L$-characters $\chi$ of $T$. The bound equivalence applied
to $a=\chi(z)-1$ identifies each factor's condition with the upper one.
A single embedding exists by separable closedness and suffices in the
forward direction. The reverse direction uses all embeddings.

`SplitWeilDepth.map_extended_weil` passes from this membership equivalence
to equality of images. For an upper point it constructs a preimage by
applying $E^{-1}$ and then $j^{-1}$ on points.

## The two normalizations

Since $e=[L:K]>0$, both $r$ and $er$ are positive. The two induced-torus
comparisons in `SplitWeilTorusStandard` reduce the minimal congruent terms
to geometric character congruences, separately over $K$ and $L$. Take
$\Omega=F^{\mathrm{sep}}$ and $\Omega'=l^{\mathrm{sep}}$ with their
respective geometric orders. The norm calculation in
`MaximalUnramified.geometricDepth_embedding_iff` gives the bound equivalence
with $s=er$. This proves the image equality for every positive depth,
including depths with $r<1\le er$.
