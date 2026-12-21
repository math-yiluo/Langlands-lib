# Counting fixed characters by the integral cokernel

Let $X$ be a finite free integral character lattice, let $\theta$ act on
$X$ by pullback, and put $d=\theta-1$. The theorem `torusFixedPoints`
proves [`TorusFixedPointsStatement`](TorusFixed.md). It identifies
injectivity of $1\otimes d$ over $\mathbb Q$ with $\det_{\mathbb Z}d\ne 0$
and, under this condition, proves finiteness and the count

$$
|\operatorname{Hom}(X,\mathbb C^\times)^\theta|
  = |\det_{\mathbb Z}(\theta-1)|.
$$

This is the lattice form of the torus count used just before (3.2.5)
in Arthur, *The Endoscopic Classification of Representations*, §3.2,
printed p. 136, `arthur-2013-endoscopic-classification`, SHA-256
`a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
Identifying the fixed points of a quotient torus that have fixed lifts
in a larger torus is a separate question.

## Proof

The key observation is that $t(\theta x)=t(x)$ exactly when $t(dx)=1$.
Thus `torusFixedEquiv` identifies the fixed subgroup with the character
group of $X/dX$ without any finiteness hypothesis. Pullback gives a fixed
character since $\theta x$ and $x$ have the same class. Conversely,
writing the target $\mathbb C^\times$ additively makes a fixed character
an integral linear map whose kernel contains $dX$. `Submodule.liftQ`
then descends the map. Evaluation on representatives proves that descent
and pullback are mutually inverse, and pullback preserves multiplication.

If $\det_{\mathbb Z}d\ne 0$, the determinant criterion for a trivial
kernel makes $d$ injective over $\mathbb Z$. In `torusFixedPoints_card`,
applying `Submodule.natAbs_det_equiv` to the resulting isomorphism
$X\simeq dX$ gives $\operatorname{Nat.card}(X/dX)=|\det_{\mathbb Z}d|$.
This number is nonzero, so the quotient is finite. Since $\mathbb C$
has all roots of unity, `CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity`
gives the same order for its complex dual and hence for the fixed subgroup.

Finally, `torusFixedPoints` uses the kernel criterion over $\mathbb Q$.
By `LinearMap.det_baseChange` the rational determinant is the image of
the integral determinant under the injection $\mathbb Z\hookrightarrow\mathbb Q$.
This gives the asserted equivalence. The nonzero order computed above also
proves finiteness of the fixed subgroup, since `Nat.card` is zero on infinite types.
