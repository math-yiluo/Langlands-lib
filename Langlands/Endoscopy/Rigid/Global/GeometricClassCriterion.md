# A criterion for the global image using geometric idèle classes

Let $K=\bar F$, $B=K\otimes_F\mathbb A_F$ and $\Gamma=\operatorname{Gal}(K/F)$.
`GeometricAdeles.ClassGroup` is the quotient $C=B^\times/K^\times$ by the
principal map, with the action `actCl` induced by the action on $B$. Write
$X\subset Y=\mathbb Z[M_i]$ for the relations and the permutation lattice
of the two-term resolution, and $f:T\to U$ for the corresponding isogeny.
This construction analyzes the kernel of the projection to the cokernel in
the first cohomology comparison of Kaletha, *Global rigid inner forms and
multiplicities of discrete automorphic representations*, §3.5.

For $u\in U(B)^\Gamma$, `LevelFirst.fixedC` projects the class of $(1,u)$
to the cokernel of the map from global crossed homomorphisms.
It is surjective by `ofFixedU_surjective` and surjectivity of the quotient
map. `fixedC_eq_one_iff_extension` proves that the image of $u$ is trivial
if and only if its composite $X\to B^\times\to C$ extends to a
$\Gamma$-equivariant homomorphism $Y\to C$.

## Proof

First, `fixedC_eq_one_iff_lift` characterizes triviality by the existence of
$a\in T(B)$ with $f(a)=u$ and with every value of $g(a)/a$ principal for
all $g\in\Gamma$. Indeed, if $(1,u)$ represents the class of a global
cocycle $z$, divide $(1,u)$ by its adelic image. This quotient is a
boundary, whose primitive $a$ satisfies the required properties.
Conversely, since $u$ is fixed, $g(a)/a$ belongs to the kernel of the
isogeny. Its principal values lift uniquely to $K^\times$ because the
principal embedding is injective by flatness. The point sequence over $K$
therefore identifies it with a unique global band point. These points
form a crossed homomorphism by injectivity and equivariance. They depend
continuously on $g$ because the embedding has a left inverse between
discrete spaces. Its inverse cocycle represents $(1,u)$.

For such an $a$, the map $Y\to C$ obtained from its values extends the
map on $X$. The condition that its Galois differences be principal says
exactly that this map is equivariant. Conversely, lift an equivariant
extension arbitrarily on the basis of $Y$, obtaining $a\in T(B)$. Then
$f(a)/u$ is principal on $X$, so it comes from some $q\in U(K)$. By
`Resolution.isogeny_surjective` there is $b\in T(K)$ mapping to $q$,
using divisibility of $K^\times$. Divide $a$ by the principal image of
$b$. This preserves the map to $C$ and makes $f(a)$ equal to $u$, giving
the lift required above.
