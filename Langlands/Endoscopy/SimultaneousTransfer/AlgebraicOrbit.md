# Rational twisted centralizers and the discriminant

The algebraic input for the orbital normalization in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.1.1 pp. 2–3,
I.1.3 p. 5 and I.2.4 pp. 34–35, is a twisted conjugation and its fixed
group (`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
We use the [twisted space](../TwistedSpace.md) chart at a rational point.
For a group scheme $G$ over a field $F$ and an automorphism $\theta$ of
$G$, `rationalTwist` gives the action

$$
   x^{-1}(p\theta)x=(x^{-1}p\theta(x))\theta.
$$

`adjointAt` is the automorphism $\operatorname{Int}(p)\circ\theta$
of the group scheme. Suppose $i:Z\to G$ represents its fixed subgroup
functor, with $Z$ smooth and affine. The following two statements are
consequences of representability, evaluated on points and on dual numbers.
They do not require a classification of strongly regular points.

* `SchemeCentralizerStatement` identifies the image of $Z(F)$ with the
  group $C$ stabilizing $p$ in the rational twisted action. `neutralPoints`
  is the image $H$ of $Z^\circ(F)$ under the inclusion followed by $i$.
  The statement includes $H\le C$ and an equivalence of sets between
  $H\backslash C$ and the
  [rational component quotient](../../GroupScheme/IdentityComponentRationalQuotient.md)
  of $Z$. The latter is finite by `finite_rationalComponentQuotient`.
  Thus the relevant count uses components seen by rational sections.
* For affine $G$, `FixedTangentStatement` identifies the kernel of
  $1-d(\operatorname{Int}(p)\circ\theta)$ with the image `neutralTangent`
  of the Lie algebra of $Z^\circ$. Here `adjointDifferential` uses the
  map on kernels of reduction over the dual numbers. Passing to the
  open identity component preserves the tangent space at the identity.

For an endomorphism $a$ of a finite-dimensional $F$-vector space $V$,
`movingDet` is the determinant of $1-a$ on $V/\ker(1-a)$. Over a
nonarchimedean local field `sqrtMovingDet` applies the
[residue-normalized absolute value](../../LocalField/ResidueNormalization.md)
and the nonnegative real square root, viewed in $\mathbb C$. On the
pinned torus differential this is the operation used for $d(\theta^*)^{1/2}$.
For affine $G$ locally of finite type, `sqrtDiscriminant` applies it to
`adjointDifferential`. At a semisimple point the fixed tangent identity
identifies this expression with the orbital normalization
$D^{\widetilde G}(p\theta)^{1/2}$. The definition takes the differential
at the given point and does not compute a semisimple part.
