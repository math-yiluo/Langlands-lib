# Proof of the reduction for elliptic maximal tori

`localEllipticTorusReduction` proves
[`LocalEllipticTorusReductionStatement`](EllipticTorusReduction.md): the
statements `ScTorusRootDatumStatement`, `WeylTwistRealizationStatement` and
`EllipticWeylTwistStatement` imply `LocalEllipticTorusStatement`.

## The Lean proof

Fix $F$, $K$ and a quasi-split $G$. The proof takes

1. the choice `a` given by `WeylTwistRealizationStatement`;
2. for this `a`, from `ScTorusRootDatumStatement` (applied with the connected
   reductive structure `hG.isConnectedReductive` of the quasi-split group), the
   affineness instance of the base-changed cover, the finite index type
   $\iota$, the root datum $P$ with `IsRootDatumOf`, its reducedness and root
   separation, and the action $\rho$ with open kernel whose coweight map at
   $\sigma$ is the Galois action of $\sigma^{-1}$;
3. from `EllipticWeylTwistStatement` applied to $P$ and $\rho$, a locally
   constant Weyl cocycle $w$ whose twisted action has no nonzero fixed
   coweight;
4. from the realization property of `a`, applied to $P$, $\rho$, $w$ and the
   ellipticity of $w$, a
   choice `b` and a linear isomorphism $e:X_*(U_K)\simeq X_*(U'_K)$ with
   $e(\mathrm{coweight}(w(\sigma)\rho(\sigma))\,\nu)=\sigma^{-1}\cdot e(\nu)$.
   The affineness instance in the binder of the realization property is a
   proposition, so the instance from step 2 fits it.

The proof returns `b`. For `IsEllipticChoice F K b`, let $\nu\in X_*(U'_K)$ be
fixed by every $\sigma$. To see that $e^{-1}\nu$ is fixed by every twisted
coweight map, apply the injective map $e$: by the intertwining property and
`LinearEquiv.apply_symm_apply` the left side becomes $\sigma^{-1}\cdot\nu$,
which is $\nu$ by the hypothesis at $\sigma^{-1}$. Ellipticity of $w$ gives
$e^{-1}\nu=0$, and applying $e$ gives $\nu=0$.
