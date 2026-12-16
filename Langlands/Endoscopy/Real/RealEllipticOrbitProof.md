# Conjugacy of twisted elements in signed elliptic charts

`Langlands.Endoscopy.Real.realEllipticOrbit` proves
[`RealEllipticOrbitStatement`](RealEllipticOrbitStatement.md). For the
orthogonal setting of AGIKMS, Appendix E.1, the argument uses the signed
plane model of the statement. Both charts are given on the same real form.
The proof compares elements in those charts and makes no assertion about
existence of charts for arbitrary elements.

## Constructing an intertwiner

Write $E,F$ for the complex charts, $s,t$ for their plane signs and $a,b$
for the complex tuples. The last plane has index `none`, denoted here by
$*$. Let $w=(p,c)$ match $a$ to $b$. Thus $a_i$ equals $b_{p(i)}$ or its
inverse according to the bit $c_i$ on each of the first $m$ planes.

`SignedOrder.pull` works from the $F$ coordinates back to the $E$ coordinates.
It reads pair $p(i)$ at $i$, exchanging its two entries if $c_i$ is set,
and leaves the last pair unchanged. The sum defining `cross` is invariant
under this permutation and each exchange. Transporting the map by the two
charts gives an orthogonal map $P$ called `changeChart`. On the ordinary
pairs, exchange interchanges the two weights $b_{p(i)}$ and $b_{p(i)}^{-1}$.
On the last pair the twist acts by $(x,y)\mapsto (b_*y,b_*^{-1}x)$.
Consequently `change_twist` intertwines the two twists whenever the last
scalars also coincide.

Choose $r$ equal to $1$ off the last plane, with $r_*^2=a_*/b_*$.
The involution $\theta$ inverts the last coordinate only, so the tuple
$a'=a/(r/\theta(r))$ has last scalar $b_*$ and unchanged ordinary scalars.
Writing $T_E$ for `twisted` and $R_E$ for `rotate`, `corrected_twist` combines

$$
P T_F(b)=T_E(a')P,\qquad R_E(r)T_E(a')=T_E(a)R_E(r)\,.
$$

The second identity is `ComplexChart.rotate_twisted`. Over $\mathbb C$,
`CompactBinary.complex_square` supplies the root. This proves sufficiency
without any restriction on multiplicities.

## Restricting to the real form

For $a,b$ coming from circle tuples $u,v$, `real_match` takes the square root
of $u_*/v_*$ in the circle using `CompactBinary.circle_square_surjective`.
The corresponding rotation commutes with conjugation by `sigma_includeCircle`
and `ComplexChart.rotate_conjugation`.

In split coordinates the real structure acts by
$(x,y)\mapsto (s_i\bar y,s_i\bar x)$ on pair $i$. This operation commutes
with exchanging the entries. When $s_i=t_{p(i)}$ and $s_*=t_*$,
`descent_pull` shows that pulling back the coordinates also transports this
real structure. Hence $G=R_E(r)P$ commutes with conjugation.

`restrict_isometry` takes coordinatewise real parts of $G$ on real vectors.
Conjugation fixes their images, so embedding the resulting real linear map
back into the complex space recovers $G$ there. The map is injective and
therefore bijective in finite dimension. The complex pairing restricted to
real vectors equals the image of the real pairing, which gives the real
isometry property. The two `Realizes` equations now restrict the intertwining
identity to the real elements $\delta,\gamma$.

In both constructions `so_of_reverse` inverts the map to obtain the required
direction of conjugacy. The source has determinant $-1$ by `det_twisted` or
`det_realizes`. Thus `soConjugate_iff` permits correcting the determinant of
the intertwiner by composing with the source element when necessary.

## Recovering the signs from simple eigenlines

Given a real conjugator $g$, `extend_intertwiner` transports the first real
chart by $g$ and uses
[`realEllipticComplexification`](RealEllipticComplexificationProof.md)
on the transported chart. The transition from $E$ to this new complex chart
extends $g$ by `transition_real` and `conjugate_transport`. It commutes with
conjugation because the signs of these two charts are identical. By `real_ext`
it suffices to check the complex intertwining identity on real vectors, where
it follows from the two realizations and the real conjugacy equation.

The spectral argument of the [statement module](RealEllipticOrbitStatement.md)
gives a matching order from this intertwiner and simplicity of the source
spectrum. `SignedOrder.Matches.simple` gives simplicity on the target too.
For a nonzero eigenvector $x$ of eigenvalue $\lambda$, the $k$-th coordinate
$z_k$ in `eigenBasis` satisfies $\lambda z_k=\lambda_k z_k$. By simplicity
only the matched coordinate can be nonzero. The inverse of `eigenBasis`
uses just the two coordinates of each pair to recover that pair, including
on the last plane. Thus `eigen_support` places $x$ in a single plane $i$.

If $(x_1,x_2)$ is its pair of split coordinates there, `pair_length` and
`eigen_sign` compute the real part of the ambient pairing as

$$
\operatorname{Re} B(x,\bar x)=s_i\bigl(|x_1|^2+|x_2|^2\bigr).
$$

The sum of squared norms is strictly positive. The extended conjugator
preserves $B$ and commutes with conjugation, so applying the same formula to
the image gives equality of the two plane signs. For each ordinary plane
`signs_of_intertwiner` uses the first source axis and the target axis specified
by the bit. For the last plane it uses the eigenvalue $+1$ on both sides.
This also covers $m=0$ and proves the full sign pullback equation.
