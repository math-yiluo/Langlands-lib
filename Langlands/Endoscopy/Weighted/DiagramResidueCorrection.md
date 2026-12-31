# The type 3 correction by squares in the root residue fields

For a diagram with signed norm characters, the factor relating the explicit products in Moeglin–Waldspurger I.6.3 and Waldspurger, *Errata* §2, has the following residue test. Count the orbit representatives satisfying all three conditions.

* The contribution has kind `doubled`.
* Inertia reverses the restricted root.
* Two is a nonsquare in the residue field of the root field.

`DiagramTransferRoots.negativeRows` is this finite set. The correction is $(-1)$ raised to its cardinality. In particular `correction_iff_even` tests whether one can drop the correction by the parity of this count. The test assumes odd residue characteristic, the spectral norm on the finite normal splitting field in the separable closure, and `NormDoubled`. The latter requires agreement with tame extensions of the quadratic norm characters only at doubled representatives. `transferRoots_normDoubled` supplies it for the signed choice of `DiagramNormCharacter`.

## Calculation

Only a doubled representative can contribute a value different from one. Its contribution is the character at two. Asymmetric characters are trivial. If the root is symmetric and inertia does not reverse it, the sign involution acts nontrivially on residues. The fixed unit norm lemma gives trivial character value at two, which is a unit since the residue characteristic is odd.

Suppose inertia reverses the root. The sign involution $\sigma$ acts trivially on residues. If the character has value one at two, the norm kernel property gives $2=x\sigma(x)$. The spectral norm is invariant under $\sigma$, hence $x$ is a unit, and reduction exhibits two as a square. Conversely, lift a residue square root to $y$ in the root integers. Then $y\sigma(y)/2$ is a principal unit, on which tameness gives value one. The character is inverted by the involution, so its value at $y\sigma(y)$ is also one. This proves `RootCharacter.ramified_two`. At the fixed argument two the character equals its inverse, so failure of the square test gives value $-1$.

The product is now the product of $-1$ over the filtered set. For a torus split over the maximal unramified extension as well as the chosen splitting field, `no_reversal_of_unramified` makes the set empty on a regular diagram. Thus `transferRoots_correction_unramified` gives a trivial correction on this normalizing data without a condition on the folding period. The calculation concerns the correction to the explicit factor, with the other terms of the absolute formula held fixed as in `DiagramErrata`.
