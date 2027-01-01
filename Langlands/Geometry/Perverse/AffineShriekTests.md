# Transfer of compact support tests through an affine projection

Let $f:Y\to X$ be an affine morphism between separated schemes of
finite type over a finite field. The condition on $H_c^0$ of all
affine étale tests passes from a Weil complex $K$ to $Rf_!K$.
Indeed, over $j:U\to X$ the cartesian square with $f$ gives an
étale map $a:V\to Y$ with $V$ affine, since $V\to U$ is affine.
Base change for the compact direct image and its composition law give
$$
H_c^0(U,j^*Rf_!K)\simeq H_c^0(V,a^*K).
$$
This proves `onTestsAffineShriek` at the original real threshold.

For an arithmetic complex in perverse degrees at least $n$, Verdier
exchange identifies the dual of its compact direct image with the
ordinary direct image of its dual. Apply `affineUpper` at $-n$ and
middle duality to deduce `ge_affineShriek`.

Consequently, if $K$ realizes a perverse object $A$, only the upper
perverse bound on $Rf_!A$ is needed to obtain another perverse object.
In `affineShriekBound` this upper bound and the criterion on $X$ are
hypotheses. Compact direct image preserves an existing upper weight
bound witnessing mixedness. The realization comparison and the
transfer of tests therefore give the desired upper weight bound on
$Rf_!K$.
