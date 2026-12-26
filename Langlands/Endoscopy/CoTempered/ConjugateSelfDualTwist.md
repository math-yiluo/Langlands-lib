# Pinned twist stability for sums of conjugate-self-dual parameters

`conjugateSelfDualTwist` proves `ConjugateSelfDualTwistStatement`. It constructs
a linear automorphism intertwining the representation with its pullback by the
pinned twist, without imposing a normalization. The proof applies
`conjugateSelfDualTwist_of_quadratic` to `quadraticLClassEquivariance` from
`MixedQuadraticEquivarianceProof`, which supplies Galois equivariance of the
general linear correspondence in the quadratic case.

## The character of the parameter

Let $\phi$ be the L-parameter supplied by `MixedOperators.HasParameter`. Write
$\alpha$ for conjugation on the Weil group induced by the quadratic lift, or the
identity in the absence of a lift. Put $\psi(w,b)=\phi(\alpha(w),b)$, with $b$ in
the Deligne $\mathrm{SL}_2$.

For each Arthur summand, `HasParity` supplies a nondegenerate invariant bilinear
pairing. Restrict it to the associated L-parameter by inserting the Artin norm
diagonal in the Arthur factor. In the quadratic case
`QuadraticWeilLift.associated_invariant` uses invariance of this diagonal under
conjugation. For the identity action we simply evaluate the invariance equation
on the graph of the diagonal. The sign of the pairing plays no further role.

In `trace_conjugate`, `conjugateDualityPairing` converts invariance into a matrix
intertwining equation. Applying it at the inverse element and using invariance of
trace under conjugation and transposition gives `associated_trace` for each
summand. Summing and using the trace formula of `HasParameter` gives

$$\operatorname{tr}\psi(w,b)=\operatorname{tr}\phi(w^{-1},b^{-1}).$$

Here `standaloneWeilEquiv_conjugation` identifies the two realizations of the
quadratic Weil action. The right side is the character of `dualL φ`. To apply
`completeReducibility` and `StandardParameter.class_eq_of_character_eq`,
`dual_class` transports the parameters to the Weil subgroup in the common
closure. Evaluating the resulting simultaneous conjugacy at the image of every
standalone Weil element gives $[\psi]=[\phi^\vee]$ in the original coordinates.

## From classes to an operator

Let $D$ be the geometric Weil–Deligne class of $\phi$, and let $c$ be the given
full geometric correspondence. The Artin image of $\phi$ is $c(D^\vee)$.
Applying `artin_smoothDual` at $D^\vee$ and using `parameterDual_involutive`
produces representatives $B$ of $c(D^\vee)$ and $A$ of $c(D)$ with a specified
equivalence $B^\vee\simeq A$ for the smooth contragredient.

By `localWDClass_dual_eq`, the geometric image of $\psi$ is also the class of
$B$. Thus `conjugate_image` obtains $A\circ\sigma\simeq B$, where $\sigma$ acts
entrywise. It uses quadratic Galois equivariance in the quadratic case. In the
other case $\sigma=1$ and `automorphicClassOf_eq_iff` suffices.

Since $B$ is irreducible admissible and the rank is positive,
`ECR.SymmetricBlocks.pinnedDualEquiv` supplies the first equivalence in

$$B\circ\theta\simeq B^\vee\circ\sigma\simeq A\circ\sigma\simeq B.$$

The second is pullback of the chosen duality equivalence. Finally,
`automorphicClassOf_eq_iff` and the equivalence in `HasParameter` identify $B$
with the given representation. Transporting the inverse composite along this
identification gives the required $S$ with $S\pi(g)=\pi(\theta g)S$.
