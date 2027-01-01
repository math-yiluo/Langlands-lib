# The diagonal frame and the two product coordinates

`unitaryFrame` proves [UnitaryFrameStatement](UnitaryFrame.md) using
the [transport identities](UnitaryTransportProof.md) of `unitaryTransport`.
We use the chart and the geometric point
conventions of [UnitaryChart](UnitaryChart.md) and the frame of
[MWParameters](../TwistedElliptic/MWParameters.md). Put
$K=\overline{\mathbb Q}$. The subscripts below start at zero, as in Lean.

## The preserved pair

The isomorphism `C.D.groupIso.symm ≪≫ C.e` identifies the geometric
quasi-split group with the matrix model of $SL_4$. The lemma
`matrix_chart` checks that passing through `geomEquiv` gives exactly
`C.m`. Pull back the maximal torus `SpecialLinear.FinSucc.diagonalTorus`
and the Borel of `SpecialPrenormRealization.upper_borel` along this
isomorphism. The torus formula on points gives diagonal matrices.
Conversely every diagonal point commutes with these matrices, so lies in
the torus by `maximalTorusCentralizer` and the comparison of centralizers
on points over an infinite field. This proves `torus_mem`.

The matrix of the pinned twist is $J(X^{-1})^t(-J)$, since $J(-J)=1$.
The equation $YJX^t=J$ is symmetric in $X,Y$ because $J^t=-J$. For
either subgroup we can take inverses within the subgroup, and the map
$V\mapsto JV^t(-J)$ sends an entry at $(3-j,3-i)$ to the entry at
$(i,j)$ up to sign. Both vanishing conditions are preserved by this
reflection. Thus membership in each subgroup is equivalent to membership
after applying the twist. On the outer Galois coset the same symmetry
shows that applying the twist after the Galois action gives the entrywise
field action. This proves Galois stability on both cosets.

Smooth closed subgroup comparison over $K$ upgrades the containment of
the torus in the Borel and the two twist invariances to statements about
subgroup functors. For the torus, Galois stability on points gives equality
of the two ranges over the descent overlap. The maximal torus descent
theorem gives a rational torus with this geometric image. The preserved
pair witnesses admissibility, so `endoscopicTorusModel` supplies the
torus with its actual conorm. `MW.Splitting.range_eq` identifies its
inclusion on geometric points. The geometric and Weyl properties follow
from `EndoscopicTorus.geometric`, `Geom.orbitProperties` and
`EndoscopicTorus.weylProperties`. Finally `AmbientTori.fixed_transporter`
multiplies a normalizer representative on the left by a torus point to
make it twist-fixed. That factor acts trivially on coinvariants, completing
the required `MW.Frame`.

## Identifying the quotient

Write $x=(x_0,x_1,x_2,x_3)$ for the four diagonal entries. Each entry
is a homomorphism to $K^\times$. They separate points by injectivity of
the chart and the torus inclusion. Every tuple with product one occurs
by surjectivity of the chart onto determinant-one matrices and the torus
membership criterion. Evaluating $\theta(x)Jx^t=J$ at $(i,3-i)$ gives
$\theta(x)_i=x_{3-i}^{-1}$.

Set $p(x)=(x_0x_1,x_0x_2)$. The section
$(a,b)\mapsto(1,a,b,(ab)^{-1})$ proves surjectivity. In each product the
twist replaces the two factors by the inverses of the complementary
entries, leaving the product unchanged by the determinant equation.
Consequently $p$ kills every $s\theta(s)^{-1}$. Conversely, if $p(x)=1$,
then $x=(v,v^{-1},v^{-1},v)$ with $v=x_0$. This is $s\theta(s)^{-1}$ for
$s=(v,v^{-1},1,1)$. By `conorm_one_iff` the two surjections have the same
kernel. Composing their quotient equivalences gives the multiplicative
equivalence `ab` on geometric points with the required values on conorms.

`Diagonal.exists_t` and `Diagonal.ab_of_diag` record the realization and
product formulas for any diagonal frame. `Diagonal.exists_fixed` applies
them to $(t,u,u^{-1},t^{-1})$, a twist-fixed point with image $(tu,t/u)$.

## The actions in any diagonal frame

The transport formula and injectivity of `C.m` give matrix $d$ for the
translated point at every lift of $g$. Its conorm therefore has coordinates
$(-1,1)$, which characterize `mu`. To compute the linear Galois action,
lift a coinvariant to a torus point and use equivariance of the conorm.
On the outer coset apply the twist once more, which keeps the conorm by
`conorm_twist`. In both cases the new representative has matrix obtained
by applying $\sigma$ to each entry. The two products therefore transform
by `onUnit` in each coordinate.

For the translation, `centralTwist_represents` lifts the central class to
a torus point whose matrix is the scalar $z_\sigma I$ of the transport
formula. Each product equals $z_\sigma^2$, hence both coordinates are $-1$
on the outer coset and $1$ elsewhere. The calculation uses only the
specified chart and its transport identities. It requires no existence
theorem for special prenorms.
