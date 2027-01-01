# Arithmetic weights on perverse subobjects and quotients

`Langlands.Geometry.Perverse.weightSubquotients` proves
[`WeightSubquotientsStatement`](WeightSubquotients.md). Let $X$ be separated
of finite type over a finite field $k$ of characteristic different from
$\ell$. Fix an embedding $\iota:\overline{\mathbf Q}_\ell\to\mathbf C$ and
$w\in\mathbf R$. For the canonical Weil realization of an object of the
middle perverse heart, each of the bounds $\le w$ and $\ge w$ passes to
every subobject and every quotient. The lower bound uses the Weil dual
with upper threshold $-w$.

The proof applies `weightSubquotients_of_punctures` and supplies
`enoughPunctures` for each nontrivial additive character. The reductions
implement the amplification argument of Beilinson, Bernstein and Deligne,
*Faisceaux pervers*, Astérisque 100 (1982), Proposition 5.3.1. The proof of
the compact-support test criterion uses relative Fourier inversion and a
Kummer twist. The following steps explain how the two arguments fit together.

## Detecting a weight bound by affine tests

For a mixed perverse realization, test the upper bound on $H_c^0$ after
every étale pullback to an affine scheme of finite type. Necessity follows
from the upper weight estimates for pullback and compact direct image.
[Induction by relative lines](HeartDetectionInduction.md) reduces sufficiency
to the passage from a base to its product with the affine line. The initial
case is a finite scheme, and any affine chart embeds as a closed subscheme of
an iterated affine line.

On a relative line the proof works separately at each finite point. It
passes to a finite étale base change and chooses a punctured open through a
lift of that point. It twists there by a Kummer line and extends by zero.
[The affine tests](PuncturedTests.md) persist under these operations.
To recover the upper bound, use the compact direct images of this extension
tensored with Fourier phases. Relative Artin vanishing supplies the lower
perverse bound. Once the upper perverse bound is available, these direct
images are in the heart, so the criterion on the base and its finite
extensions applies. [The Fourier tests](PhaseWeightBound.md) then recover
the weight bound by inversion on the fibres. Restricting to the open,
removing the twist by finite étale descent and detecting the bound at finite
points proves the relative line step.

## Obtaining nonpositive compact images

The key to choosing the puncture is [finiteness of the critical
support](CriticalSupport.md). A complex of perverse degrees at most zero
fails the upper stalk inequalities for degree $-1$ at only finitely many
points. Outside their projected images an immersion through the base point
can be chosen to avoid them. The [relative line estimate](CriticalProjection.md)
then increases the improved upper bound by at most one.

At the exceptional base points [a single puncture](GoodPuncture.md) works
on suitable smooth locally closed test schemes. The restricted complex has
lisse cohomology near the puncture, hence is dualizable there. After extension
of the field and translation, a nontrivial Kummer twist makes the direct
image clean along zero. [The two affine charts](CleanLinePush.md) give
nonpositivity of the compact projection. The argument still applies after
finite étale base changes and insertion of a Fourier phase, by
[local dualizability and the projection formula](CleanPhase.md).
[The construction](EnoughPunctures.md) avoids the chosen finite point and
provides all the required tests.

## From detection to the four assertions

[Realization and duality](LineStepReduction.md) give the same criterion for
the Weil dual. In the cokernel triangle of a monomorphism, compact-support
Artin vanishing in degree $-1$ makes the degree-zero tests injective.
[Ordinary Weil sheaf bounds and detection](AffineWeightTests.md) give the
upper bound on the subobject. Applying the dual argument to the kernel
triangle gives the lower bound on a quotient.

Rotating the triangles gives the other two bounds with an error of one.
[The external square](WeightTestsAndSquare.md) preserves monomorphisms and
epimorphisms and doubles and reflects the thresholds for mixed endpoints.
The relevant endpoints are mixed by the given bound and stability of
mixedness under subquotients. [Iteration](WeightAmplification.md) halves
the error at every step. Continuity of the Frobenius eigenvalue inequalities
at each finite point removes it for every real $w$.
