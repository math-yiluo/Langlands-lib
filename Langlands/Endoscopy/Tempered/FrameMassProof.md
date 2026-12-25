# The stabilizer intersection in a moving frame

`Langlands.Endoscopy.Tempered.frameMass` proves
[`FrameMassStatement`](FrameMassStatement.md).
Write $x=N.x$, $X=T.x$ and $y_n=(s^2)^n(g_n^{-1}\cdot X)$.

First, every endomorphism sufficiently near the identity takes a fixed
compact open $U\subset Y$ into itself by continuity of evaluation and
compactness. The units form an open subset, with continuous inversion, so
near the identity the preimage of $U$ also equals $U$. Choose a continuous
linear left inverse $p$ of the injection $C_x$. For $D$ near $C_x$ the map
$1+(D-C_x)p$ is near the identity and carries $C_x$ to $D$. Thus
$D^{-1}(U)=C_x^{-1}(U)$.

Choose a neighborhood $P$ of zero in the parameter space so that eventually
$L_n P$ lies both in the normalization domain for $T$ and in the inverse
image of the chart source under $C_X$. Since $C_x$ is a closed embedding,
a sufficiently small neighborhood of zero in the chart source pulls back
into $P$ and the normalization domain for $N$. Inside its chart image,
choose a compact open identity neighborhood and then an open subgroup $K$
contained in it. This subgroup is closed and therefore compact. Take
$U=e^{-1}(K)$ within the source of the chart. It is compact open and
contains zero. The parameter set $M=C_x^{-1}(U)$ is also compact open and
contains zero, hence $0<db(M)<\infty$.

The preceding stability argument gives $C_{y_n}^{-1}(U)=M$ eventually.
An element $h$ stabilizing $X$ lies in $g_n K g_n^{-1}$ precisely when
$g_n^{-1} h g_n=e(z)$ for $z\in U$. This element fixes $y_n$, so
$z=C_{y_n}(b)$ for some $b\in M$. Equivariance gives
$h=e(C_X(L_n b))$. Conversely any such element of the stabilizer lies in
the conjugated subgroup. With the identity conjugator and identity change
of coordinates the same argument applies at $x$.

Thus the first mass is $c=r\,db(M)\ne0$ and the second is
$ar\,db(L_n M)$. Apply `map_linearEquiv_addHaar` to the inverse linear
map to compute the image volume. Its multiplier is the Haar character of
$\det L_n=(s^d)^n$, yielding the claimed formula.
