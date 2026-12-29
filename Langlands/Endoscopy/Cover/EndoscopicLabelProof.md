# Constructing the label and comparing sign choices

`Langlands.Endoscopy.Cover.endoscopicLabel` proves `EndoscopicLabelStatement`.
The construction follows the two coordinates in Kaletha, *Covers of reductive
groups and functoriality*, Lemma 3.1.2 and (3.1.3).

**The first coordinate.** Apply the relative Tits product
`TwistData.lift_mul_lift` and rewrite its sign with `TwistData.titsSign_eq`.
At the identity the indexing set is empty, giving $m(1)=1$ by cancellation.
Now `titsLift` puts the section in the subgroup and gives a unique torus
two-cocycle $z$ for its defect. Cancel the section and use injectivity of
the torus map to identify the values of $z$ with the products of
$\beta(-1)$. On each lattice element a factor evaluates to an integral
power of $-1$. Thus the product has square one.

**From unit points to multipliers.** The torus action of the section
is the prescribed one by `TwistData.isGaloisWeylTwist`. For each nonzero
complex parameter $r$, `simpleValues_surjective` supplies a torus element
whose simple root values are all $r$. Equivariance on the coroot basis
shows that its transform still has value $r$ at the target simple root.
Conjugate the equation at the unit point by these torus elements. This
gives the signed action at $r$. The equation at zero holds since each root
homomorphism takes zero to the identity.

**The second coordinate.** Apply `pinningCorrection` to get the unique
multipliers and their differential. `endoscopicPair` turns them into a
locally constant adjoint cochain $c$ of square one with the required
differential, and supplies a normalized lift. The basis evaluations of the
lift give the multipliers, so correcting the section preserves the root
parameters and gives defect in the adjoint kernel. Form the hypercocycle
with `HyperCocycle.mk`. Uniqueness follows by checking the first projection
and the evaluations of the second projection on the basis. On the dual of
the first projection its character evaluates at $z$ by definition.

**Changing signs.** For a rescaling $d$ the new multiplier at $(w,i)$ is
$d_i d_{\pi(w)^{-1}i}^{-1}\varepsilon(w,i)$. The extra factors cancel in
the differential. Apply `endoscopicPair` to the rescaled parametrizations
and use its basis formula to identify the ratio of the two cochains with
the principal cochain of `adjointPoint e d`. The hyperclasses coincide by
`hyperClass_eq`, and `hyperCocycle` gives the equality of the restricted
characters.
