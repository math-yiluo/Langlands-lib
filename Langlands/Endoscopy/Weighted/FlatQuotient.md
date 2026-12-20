# Projecting the real cocharacter space

The comparison in C. Halleck-Dubé, *The weighted fundamental lemma for
non-split groups*, arXiv:2611.26750v1, Lemma 17.18, pp. 180–181, involves
both lattice indices and relative real spaces. `CenterPresentation.FlatQuotient`
is a linear algebra criterion for constructing the `Realization` used in
`RealLattices`.

Let $a:X\to Y$ put the integral group in a rational vector space, let
$N_L$ be the rational span of $a$ applied to the relations at $L$, and
let $F:Y\to W$ be a surjection inducing the given projection on $X$.
Assume $\ker F=N_\bot$. In real coordinates $e$ suppose that the extended
$N_L$ identifies with the orthogonal complement of the flat $U_L$.

`FlatQuotient.realization` uses the orthogonal projection onto $U_\bot$.
Right exactness identifies the kernel of the extended $F$ with the
extension of $N_\bot$, hence with the kernel of the projection in these
coordinates. Composing the projection with a linear section of the
extended $F$ therefore gives an injection, and precomposing it with the
extended $F$ recovers the projection. Extension of scalars carries the
span of the projected relations to the image of the extended $N_L$.
Finally $U_L\subseteq U_\bot$, so projecting $U_L^\perp$ onto $U_\bot$
subtracts a vector in $U_\bot^\perp\subseteq U_L^\perp$ and fixes every
vector in $U_\bot\cap U_L^\perp$. The image is precisely the relative
space. The criterion leaves the kernel and orthogonality identities for
the root datum to be checked separately.
