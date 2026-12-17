# Verdier duality via the tensor criterion

`Langlands.Geometry.Perverse.middleDuality` proves
[MiddleDualityStatement](MiddleDuality.md) for $X$ separated of finite
type over a perfect field of positive characteristic different from
$\ell$. Write $\omega_X$ for the dualizing complex. The proof first
establishes
$$
 K\in{}^pD^{\le n}(X)
 \quad\Longleftrightarrow\quad
 \forall A\in{}^pD^{\le -n-1}(X),\quad
 \operatorname{Hom}(A\otimes^{\mathbf L}K,\omega_X)=0.
$$
It uses both directions of this criterion in the same induction on closed
subsets. When transporting vanishing along an equivalence of Hom sets, the
proof compares the images of an arbitrary map and the zero map. Both
images belong to a Hom set with only one element.

## Smooth calculation

Suppose $K$ has lisse cohomology on an irreducible smooth scheme of
dimension $d$. By [the lisse support bound](LisseSupportBound.md), the
upper perverse bound $n$ implies the ordinary upper bound $n-d$.
[Dualizing vanishing](DualizingVanishing.md) then gives the tensor test,
since $(n-d)+(-n-1)<-d$. The symmetry of tensor exchanges the two factors.

Conversely, fix $q>n-d$ and a locally free sheaf $M$ in degree zero.
By [lisse Verdier duality](LisseVerdierDual.md), $D M$ is concentrated in
ordinary degree $-2d$. The [ordinary bound](OrdinaryBounds.md) gives it
perverse upper bound $-d$. Thus $(D M)[q]$ has perverse upper bound
$-d-q\le -n-1$ and can serve as the test object. The pairing with $D M$
and the shift isomorphisms give
$$
  \operatorname{Hom}(K[q],M)
  \simeq \operatorname{Hom}(D M\otimes^{\mathbf L}K[q],\omega_X)
  \simeq \operatorname{Hom}((D M)[q]\otimes^{\mathbf L}K,\omega_X)=0.
$$
In `smoothUpper` the shifts move in the ambient derived category, using
the shift isomorphisms of the inclusion of bounded constructible objects.
Shifting back kills every map $K\to M[-q]$.

Given an ordinary upper bound $b>n-d$, the ordinary truncation
$\tau^{\ge b}K$ is a single lisse sheaf in degree $b$. The map from $K$ to
that truncation vanishes by the preceding calculation. The universal
property of truncation then kills its identity, reducing the bound by
one. Boundedness supplies an initial bound, so `lisseUpper` reaches
$n-d$ in finitely many steps. This implies the perverse bound.

## Passage to the whole scheme

For an open or closed immersion $j:Y\to X$, the functor $Rj_!$ preserves
the upper bound on test objects by [extension by zero](OpenRestriction.md)
or [closed direct image](ClosedImage.md). The exceptional projection
formula, exceptional adjunction and $j^!\omega_X\simeq\omega_Y$ give
$$
 \operatorname{Hom}(Rj_! A\otimes^{\mathbf L}K,\omega_X)
 \simeq \operatorname{Hom}(A\otimes^{\mathbf L}j^*K,\omega_Y).
$$
This proves that the tensor test restricts to $Y$.

Conversely, the tests on an open and its closed complement imply the
global test. Apply the localization triangle to $A\otimes K$. The two
outer Hom groups vanish by the monoidality of pullback and exceptional
adjunction, using the comparison of proper and exceptional direct image
on the closed part. For the support condition itself use
[detection on an immersion cover](ImmersionSupport.md). The analogous
passage from the reduction uses the invertible unit for restriction and
direct image and the upper bound for closed direct image.

Noetherian induction on closed subsets now applies. On the reduced
nonempty scheme choose a nonempty smooth irreducible open on which $K$
has lisse cohomology by [generic lissity](GenericLissity.md). Its
complement has strictly smaller closed image, so the induction hypothesis
applies there. On the empty scheme the support condition is vacuous and
all bounded constructible objects vanish.

Finally `testDual` uses tensor symmetry and internal Hom adjunction to
replace the maps out of $A\otimes^{\mathbf L}K$ by maps $A\to D K$.
Their vanishing for $A\in{}^pD^{\le -n-1}$ is the [definition](Basic.md)
of $D K\in{}^pD^{\ge -n}$. Applying the resulting equivalence to $D K$
at degree $-n$ and using constructible biduality $K\simeq D D K$ proves
the other exchange of bounds.
