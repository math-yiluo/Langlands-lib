# Parabolic orbit coordinates and the split orbital integral

Let $d$ belong to a standard real block Levi $M$ with upper radical $U$,
and suppose its image in $G=\mathrm{GL}_n(\mathbb R)$ is regular semisimple.
On $(M_d\backslash M)\times U$, `realParabolicOrbit` takes $([a],v)$ to
$v^{-1}a^{-1}dav$ in $G$ using the standard Levi embedding. This is the
conjugate in `realParabolicOrbitChart` with compact coordinate one.

For any nonzero regular right invariant measures on $G_d\backslash G$ and
$M_d\backslash M$ and any Haar measure on $U$, `integral_realParabolicOrbit`
provides one positive $b$ such that every continuous $F:G\to\mathbb C$
invariant under orthogonal conjugation satisfies

$$
 O_d(F) = b \int_{(M_d\backslash M)\times U} F(v^{-1}a^{-1}dav)\,d([a],v).
$$

Indeed, push the product measure through the parabolic chart. Orthogonal
conjugation invariance removes the last coordinate and its total mass is
absorbed into the positive scalar. This argument uses the integral of a
function of the first variable on a product, with the usual total Bochner
integral convention.

For a diagonal $d$ with distinct real entries, `integral_realSplitOrbit`
uses singleton blocks. The Levi is commutative, so its centralizer quotient
is a singleton and the point mass is right invariant. Transporting the
chosen volume `realUnipotentVolume` to the radical gives

$$
 O_d(F)= b\int_N F(v^{-1}dv)\,dv
$$

on the usual upper unipotent group $N$. The scalar is common to all such
functions, as needed when comparing linear and signed-square orbital integrals.
