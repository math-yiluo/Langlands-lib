# Descent and transport for twists of a tame point

`Langlands.Endoscopy.Weighted.transportedTwist` proves
[`TransportedTwistStatement`](TransportedTwist.md). Write $K=F^{\rm sep}$,
$o$ for the origin, $\eta$ for the base point and $\tau=\operatorname{ad}(\eta)$
on $G(K)$. The proof compares two descriptions of $\xi=y\eta y^{-1}$.
Its coordinate at $o$ gives an automorphism over $F$, and its expression as
a conjugate gives the comparison of connected centralizers over $K$.
In the right conjugation convention of `TwistedSpace`, $\xi$ is
`B.conj y⁻¹ T.base`.

## Descent of the coordinate

Let $i:D\to G$ be the given neutral fixed group of $\alpha$ and let
$N=i(D(K))$. By `IsConnectedFixed.comp_eq`, $\alpha\circ i=i$.
Consequently $\tau$ fixes $N$ pointwise. It also fixes the other generator
$Z(G(K))^\tau$ of $I$, so `isotropy_fixed` puts all of $I$ in its fixed
subgroup.

For each $\sigma\in\operatorname{Gal}(K/F)$, the defect
$\sigma(y)^{-1}y$ belongs to $I$. Since $\tau$ comes from $\alpha$ over
$F$, it commutes with $\sigma$. Applying $\tau$ to the defect gives

$$
\tau(\sigma(y))^{-1}\tau(y)=\sigma(y)^{-1}y,
\qquad
\sigma\bigl(y\tau(y)^{-1}\bigr)=y\tau(y)^{-1}.
$$

The second equality is `fixed_coordinate`. For the affine group $G$,
[`GaloisPoint.mem_range_extend_iff_algebraic`](../../GroupScheme/AlgebraicGaloisPointDescent.md)
therefore gives $b\in G(F)$ with image $y\tau(y)^{-1}$. This descent
allows the infinite Galois extension $K/F$. Writing $\eta=a o$ with
$a\in G(F)$, the commuting torsor actions give
$\xi=y\tau(y)^{-1}\eta=(ba)o$. Thus `rational_coordinate` supplies the
rational coordinate $h=ba$ at the origin.

## The action and the integral model

Set $\delta=\operatorname{Int}(h)\circ\beta$. In `action_coordinate`,
the pullback of the section $h$ to $K$ is its image under
`twistRationalMap`. The action of the inner automorphism on this test
scheme and `TwistedSpace.ad_left` identify the action of $\delta$ with
$\operatorname{ad}(\xi)$.

If $\xi$ lies in the twisted unit, it also has an integral coordinate.
Injectivity of the left chart and of coefficient extension identifies this
coordinate with $h$. Conjugation by a section of the model lifting $h$
extends $\operatorname{Int}(h)$ by `baseChange_innerIso_hom` and
`innerIso_hom_comp`. In `integral_action` the composite with the supplied
extension of $\beta$ is an isomorphism of the model. This step uses the
extension at the origin. It requires no extension of $\alpha$ or integral
representative of $y$.

## Geometric comparison and the power relation

The torsor calculation `ad_conjugate` gives
$\operatorname{ad}(\xi)(yxy^{-1})=y\tau(x)y^{-1}$. The equivalence
`baseChangeCoeffEquiv` identifies the $K$-points of $G_K$ with the
coefficient points $G(K)$ and respects the maps of group schemes. Under
this equivalence conjugation by $y$ is induced by an inner automorphism
$e$ of $G_K$. Since $F$ has characteristic zero, $K$ is algebraically
closed. The group $G_K$ is smooth, hence reduced and locally of finite
type, and affine, hence separated. Thus
[`hom_ext_rationalPoints`](../../GroupScheme/SchemeActionRationalPoints.md)
turns the point calculation into the scheme equality
$\delta_K\circ e=e\circ\alpha_K$ in `geometric_comparison`.

`CentralizerModelReduction.aut_pow_comm` carries this equality to the
$m$-th powers. Base change respects powers and $\alpha^m=1$, so cancelling
$e$ gives $(\delta^m)_K=1$. The field extension is faithfully flat and
quasi-compact, so pullback is faithful. This proves $\delta^m=1$ over $F$
in `descend_power`.

## The connected fixed image and the fixed center

Apply [`primeToFixed`](PrimeToFixedProof.md) to $\delta$ with the given
group bound, positivity of $m$ and coprimality with the residue
characteristic. It supplies a neutral fixed group and shows that every
such $j:H\to G$ is a closed subgroup with $H$ connected reductive.

By [`IsConnectedFixed.baseChange`](IntegralFixedCosetCompletedProof.md),
$i_K$ and $j_K$ are neutral fixed groups for the respective base changes.
The map $e\circ i_K$ is fixed by $\delta_K$, has connected source and takes
the identity to the identity. Hence
[`IsConnectedFixed.exists_eq_of_connected`](FixedNeutralPoints.md)
lifts each of its $K$-points through $j_K$. Applying the same argument to
$e^{-1}\circ j_K$ gives the reverse inclusion. The lemmas `neutral_lift`,
`neutral_iff` and `transported_range` implement these two directions and
convert the images back to coefficient points, giving $N'=yNy^{-1}$.
Finally, conjugation preserves the center and intertwines the actions, so
it takes one fixed center onto the other. Mapping the join with $N$ gives
$I'=yIy^{-1}$ by `isotropy_map`. Both image comparisons hold throughout
the twist locus, including outside the twisted unit.
