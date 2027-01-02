# The anisotropic torus in the projective centralizer

`pgl2Centralizer` proves `PGL2CentralizerStatement`. Write $q$ for the given
adjoint quotient, $M=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$,
$\epsilon=[M]$, and $N$ for the norm-one torus of $\mathbb Q[i]/\mathbb Q$.
The proof uses the field calculation of `PGL2InvolutionStatement` in the
coordinates supplied by `PGL2QuotientStatement`. It identifies the neutral
centralizer of $\epsilon$ by first computing the **full** scheme centralizer
of the auxiliary point $[I+M]$.

## Descending the matrix map through squaring

`norm_geometry` applies `EllipticSL2.scheme` to the nonsquare $-1$ to obtain
the torus property and anisotropy of $N$. For $x=a+bi$ of norm one,
`normMatrix` uses $x^{-1}=a-bi$ as the input to `schemeEmbed`. This switches
the matrix convention to multiplication by $x$ on the ordered basis $(1,i)$,
with matrix $aI+bM$. Let $f$ be this morphism followed by $q$.

The key step is to construct a closed immersion $j:N\to G$ satisfying
$$j(x^2)=f(x).$$
In `scalar_square` a scalar matrix of determinant one squares to the identity,
and the matrix representation is faithful. Conversely, if $x^2=1$, the real
part gives $a^2-b^2=1$. Subtracting this equation from $a^2+b^2=1$ forces
$b=0$ over a field of characteristic zero. Thus the geometric kernel of $f$
is exactly the geometric kernel of squaring.

`range_le_geom` uses Cartier smoothness in characteristic zero to obtain a
reduced source for `SplitExistence.range_le_of_extPoints`. For an affine group
of finite type over $\mathbb Q$, containment of its geometric image in a closed
subgroup then gives containment of the subgroup functors. Applying this to the
two kernels in both directions proves equality of the scheme kernels.

`descend_square` factors each map by `affineHomImage` into an fppf quotient
and a closed immersion. Squaring is surjective on geometric points by taking
roots coordinate by coordinate in a splitting of $N$ over
$\Omega=\overline{\mathbb Q}$. Thus its closed image represents all of $N$.
`FppfQuotientComparison.iso` identifies the two quotient objects by their
common kernel, giving $j$ and the displayed identity.

To see the relation with $[z]\mapsto z/\bar z$ in the statement page,
consider the invertible multiplication matrix of $z$ over $\Omega$. Choose
$r$ with $r^2=(z\bar z)^{-1}$. Then $x=rz$ has norm one and
$x^2=z/\bar z$, so $j(z/\bar z)=[z]$. In Lean, `scalar_normalize` and
`matrix_range` use this determinant normalization to recover a norm-one unit
from any geometric class in `torus`. The square root is needed only over an
algebraically closed field.

## Recognizing the neutral subgroup

`mem_regular` specializes the nearby-point calculation to $t=1$. Over every
field above $\mathbb Q$, the centralizer of $[I+M]$ in the quotient coordinates
is `torus`. Over $\Omega$ this is precisely the image of $j$ by the preceding
calculation. The point centralizer is closed and representable, so `geom_eq`
upgrades this equality to equality of subgroup functors in `torus_model`.
Write $T$ for this common subgroup.

Both $\epsilon$ and $[I+M]$ belong to $T$. Commutativity and connectedness
place $T$ inside the neutral centralizer $D$ of $\epsilon$. For the reverse
inclusion let $u:D\to G$ be `neutralι` and $d$ the class of the reflection
$\operatorname{diag}(1,-1)$. The two-coset description of the full centralizer
implies that for every geometric point $y$ of $D$, either $u(y)$ or $u(y)d$
lies in $T$. In `two_closed` the two closed inverse images cover all closed
points, hence the entire space by density. Irreducibility of $D$ makes one
inverse image the entire space, and reducedness gives a factorization of the
corresponding morphism through the closed subgroup. Evaluating at the identity
excludes the translated morphism since $d\notin T$. Thus $u$ factors through
$T$.

The two representations of $T$ yield an isomorphism $N\simeq D$ over $G$.
Invariance of split rank under isomorphism transfers anisotropy. For the
inverse image on **every** field, `preimage_of_regular` returns to
`mem_regular` and applies `mk_mem_torus` to the given matrix. This gives
exactly `upstairs`, the matrices commuting with $M$.

## Maximality, Borel pairs and the stable subgroup

Any element centralizing $T$ centralizes $[I+M]$ and therefore lies in $T$.
Commutativity gives the reverse inclusion. This proves maximality by the
self-centralizer criterion and also gives maximality after base change to
$\Omega$. There the torus splits, so it lies in a Borel subgroup. Conjugation
by $\epsilon$ restricts to inner automorphisms of both members of this Borel
pair. `semisimple_of_torus` supplies the intertwining identities for twisted
semisimplicity and deduces equality of the respective ranges for
quasi-semisimplicity.

Finally, `stableCentralizer` describes the geometric points of the stable
subgroup as products of a central factor and a point of $D$. The adjoint
quotient has trivial center, so the stable subgroup and $D$ have the same
geometric points. `stable_iso` applies `geom_eq` again and uses uniqueness of
the representing object to obtain the isomorphism commuting with the two
inclusions into $G$.
