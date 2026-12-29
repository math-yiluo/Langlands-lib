# A compactly supported lift on a regular slice

`Descent.lift_test` and `Descent.zero_off` prove the orbital integral part of
`RegularDescentStatement`. The construction uses the local adjoint slice theorem,
coherence of the orbit measures and local constancy of the discriminant on the
regular locus. It works over the characteristic-zero nonarchimedean local fields
of that statement.

Write $T$ for the rational stabilizer of $y$, $\mathfrak t$ for `Cartan G y`,
and $U$ for the prescribed compact open subset of $\mathfrak t$. All points of
$U$ are regular with stabilizer $T$, and no two distinct points of $U$ are
rationally conjugate. The set `saturation U` consists of all rational conjugates
of points of $U$.

## Coordinates and extension by zero

The continuous map `WeylFibres.orb` takes $(z,Tg)$ to $g^{-1}\cdot z$.
`orb_injective` proves injectivity on $U\times (T\backslash G(F))$. Indeed,
$g^{-1}\cdot z=h^{-1}\cdot w$ implies $w=(hg^{-1})\cdot z$, so $z=w$ and
$hg^{-1}\in T$.

`orb_nhds` shows that the image of a product of neighborhoods of $z\in U$ and
$Tg$ is a neighborhood of $g^{-1}\cdot z$. The equality of tori identifies
$\mathfrak t$ with the Lie centralizer of $z$ by
`WeylCartanFacts.cartan_eq_iff_torus_eq`. This centralizer and the image of
$\operatorname{ad} z$ are complementary by `WeylCartanFacts.isCompl_cartan_range`.
Apply `RationalLie.adjointSlice_nhds_one` at $z$, restricting $a$ near the
identity so that $Ta^{-1}g$ belongs to the prescribed quotient neighborhood.
Translating the resulting neighborhood by $g^{-1}$ gives the claim since
$g^{-1}\cdot(a\cdot v)=(a^{-1}g)^{-1}\cdot v$.

`exists_piece` takes the image of a compact open neighborhood of the identity
in $G(F)$ under the open quotient map. This gives a compact open set $D$ of
finite positive volume $c$ for the quotient measure $\nu_y$ by regularity and
positivity on nonempty opens. In `extend_rectangle`, a locally constant function
$b$ on $U$ gives the value $b(z)$ on the image of $(z,q)\in U\times D$ and
zero outside the image. Injectivity makes this unambiguous, and `orb_nhds`
gives local constancy at points in the image. Compactness of the image in the
Hausdorff Lie algebra makes its complement open and keeps the closed support
inside the image. In particular, the resulting function is Schwartz–Bruhat.

## Orbital values

With $d(z)$ denoting `lieDiscriminantFactor F z.val`, set
\[
 b(z)=\frac{\varphi(z)}{d(z)c}.
\]
The regular-locus theorem gives local constancy of $d$ near every $z\in U$,
and regularity implies $d(z)>0$. For the extension $f$, injectivity on the
whole quotient gives $f(g^{-1}\cdot z)=b(z)\mathbf 1_D(Tg)$, including when
$Tg$ lies outside $D$. By `orbitalIntegral_eq_of_torus_eq` and coherence we can
integrate this function against $\nu_y$ for every $z\in U$. The normalized
integral is $d(z)c b(z)=\varphi(z)$, and `Kernel.J_smul` gives the same value
at every conjugate. Outside `saturation U` the orbit misses the closed support,
so `zero_off` gives zero by the defining integral at regular points and by the
zero extension of `Kernel.J` elsewhere.
