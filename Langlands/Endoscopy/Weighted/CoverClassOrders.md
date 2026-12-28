# The compact orders of a regular class

The torus normalization in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4, pp. 144–146, enters descent at an original regular class and a refined class in the covering group. This module computes the compact mass using the two algebraic stabilizers, allowing ramified stabilizer tori.

`RationalLie.StabilizerTorus` gives a maximal torus representing the full centralizer of a Lie element. `ofRegular` extracts such a torus from `RegularTorus`. Its `points` identify topologically with the rational stabilizer through the given inclusion. Its `order` is the index of the positive subgroup in the largest compact subgroup, as used by `LieSumData.compactOrder`.

`CentralizerCover.TorusModel.power_reduction` obtains the central product and its prime-to-residue-characteristic power section from the ambient group bound. The closed inclusion of the connected centralizer supplies the bound for this group. The map of the chosen integral models and reductivity supply the other hypotheses of `exists_power_reduction`.

For a class chart \(R\), let \(V\) represent the stabilizer of its Lie element, \(W\) the stabilizer of the covering element at any refinement, and \(Z\) the central torus of this reduction. Writing \(c\) for the compact order, `classMass_orders` proves

\[
 R.\mathrm{classMass}=\frac{c(Z)c(W)}{c(V)}.
\]

The projection of Lie algebras identifies the stabilizers at the selected transporter. The integral center lies in the lower compact subgroup, the two integral levels agree under pullback and commutators lift to the simply connected cover. These facts permit `stabilizer_mass` with the quotient by the image of the covering group. Uniqueness of the largest compact subgroup identifies the result with the original class mass.

`classMass_one_iff` gives the exact test \(c(Z)c(W)=c(V)\). `upper_order_eq` compares two refinements of a single original class using the same lower and central tori. The left side of the mass formula is independent of the refinement, and cancellation of the positive lower and central orders gives equality of the two upper orders.
