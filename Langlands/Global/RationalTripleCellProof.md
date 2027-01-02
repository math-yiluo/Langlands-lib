# Detecting rational points of the three-factor cell

`rationalTripleCell` proves `RationalTripleCellStatement`. The geometric input is
`Dynamic.isOpenImmersion_tripleCellMultiplication`, applied to the given representatives
of the opposite unipotent subgroup $V$, the centralizer $Z$ and the unipotent subgroup
$U$. Write $m$ for the multiplication map $V\times(Z\times U)\to G$ and suppress
subgroup maps in formulas.

For $t\in Z(F)$ and principal adelic points $y$ of $V$ and $x$ of $U$, put
$\varphi(t,y,x)=y^{-1}t x$, using the diagonal image of $t$. This is principal by
naturality of the diagonal map. Since $m$ is an open immersion, it is a monomorphism,
so its value on the adelic test scheme determines all three factors. The point $y$
is recovered by inversion. To recover $t$ from its diagonal image, the proof uses
`rational_injective` on $Z$, which is affine because it is closed in the affine group $G$.

Fix an infinite place $v$. Now let $y,x$ denote arbitrary adelic points of the two
outer groups and $g$ a principal point of $G$. Write $r$ for the local component of
the $n$th power of the inverse ray. It belongs to $Z(F_v)$ because the cocharacter
has image in its centralizer. Suppose
$$
 y_v^{-1}g_v x_v r = a b c, \qquad
 (a,b,c)\in V(F_v)\times Z(F_v)\times U(F_v).
$$
The identity
$$
 g_v=(y_v a)(b r^{-1})\big((r c r^{-1}) x_v^{-1}\big)
$$
gives a lift of $g_v$ through $m$, since the centralizer normalizes $U$.

Write $g_0$ for a point over $F$ giving $g$. The local point is obtained by
precomposing $g_0$ with $\operatorname{Spec} F_v\to\operatorname{Spec} F$.
The source is nonempty and the target has one point, so the image of $g_0$ lies
in the image of $m$. The lifting property of the open immersion gives a factorization
$g_0=A T C$ over $F$. Projecting the lift and taking the principal images of
$A^{-1}$ and $C$ in the two outer groups gives the desired preimage of $g$ under
$\varphi$.
