# Exterior forms on an affine product

Let \(P\) be a pushout of commutative \(R\)-algebras \(A\) and \(B\).
In each degree \(n\), `kaehlerExteriorProductEquiv` identifies
\(\bigwedge_P^n\Omega_{P/R}\) with the sum of
\(\bigwedge_A^p\Omega_{A/R}\otimes_R\bigwedge_B^q\Omega_{B/R}\)
for \(p+q=n\).

The Kähler module on the product splits into the two relative Kähler
modules over the opposite factors. Their powers are scalar extensions of
the two original powers. The two extended modules are tensored over
\(P\), which cancels the scalar extensions and gives a tensor over \(R\).
The exterior product comparison assembles these isomorphisms.

On a single scalar extension, `baseChangeExteriorFormsEquiv`
identifies the scalar tensor of the original exterior forms with the
exterior forms relative to the new base. A scaled differential
monomial maps to the monomial of the extended functions with the
extended coefficient, multiplied by the scalar in the tensor.

On a tensor of exterior products of derivatives, the equivalence sends
each derivative to its pullback and wedges the two sequences in order.
This is the affine graded module identification underlying the de Rham
product comparison. [Stacks Project, Tag 0FM9](https://stacks.math.columbia.edu/tag/0FM9)
