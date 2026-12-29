# Intrinsic local volumes of signed twisted centralizers

`SignedCentralizerMass` expresses the volume comparison in the signed
transfer chart. Let $M$ be a measure on the twisted centralizer of $y$ in
$G$. Use a homomorphism $\iota:H\to G$, a map $e:T\to H$, a character
$\psi$ of the ground field and a bilinear form $\beta$ on $T$. For
$p\in G$ and a linear endomorphism with kernel $K$, the coefficient $a$
means that on all compact opens $S$ inside some neighborhood of zero in
$K$,
$$
 M\{u:p^{-1}up\in\iota(e(S))\}=a\,db(S),
$$
where $db$ is the self-dual measure for $\psi$ and $\beta|_K$. Volumes
are taken with `Measure.real`.

`SignedCentralizerMassStatement` treats the signed inverse transpose
involution $\theta$ on $G=\mathrm{GL}_n(E)$ for an involution of a finite
extension $E/F$. Here $F$ is a characteristic-zero nonarchimedean local
field, and $E$ is a complete ultrametric normed $F$-algebra. The image
of $H$ is the fixed group. A finite-dimensional ultrametric normed
$F$-space $T$ embeds linearly by $i$ into the matrices, with the $H$-action
given by conjugation. Use an exponential chart at zero, commutators $d_x$
and the nondegenerate product trace form with field trace. Let $t\ne0$
and suppose $i(x)$ has separable characteristic polynomial. For two
points $tx,tx'$ of the chart source suppose
$$
 p^{-1}y\theta(p)=\iota(e(tx)),\qquad
 q^{-1}y\theta(q)=\iota(e(tx')).
$$
If $a$ is a volume coefficient at $p$ for $\ker d_x$, some $j\in H$
satisfies $\iota(j)=q^{-1}p$ and $jx=x'$. At $q$ for $\ker d_{x'}$ a
real number $b$ is a volume coefficient exactly when $b=a$.

This is an internal consequence of the transporter identity for fixed
exponentials and change of variables for self-dual measures. Conjugation
identifies the two kernels and their restricted trace pairings. A single
compact open of positive finite volume inside both comparison neighborhoods
determines the coefficient. Existence of the first coefficient is an input.
