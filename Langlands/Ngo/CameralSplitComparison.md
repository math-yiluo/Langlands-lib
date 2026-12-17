# Comparison after choosing a regular lift and a conjugator

Suppose the discriminant is invertible in a test algebra $A$. Given a toral
lift $x$ and a transporter $g$ from its tangent vector to the value of the
section, `Cameral.IsComparison.split` proves bijectivity of any comparison
on $A$ and agreement of any two comparisons there.

Projection to the ambient group is injective by the closed stabilizer
inclusion and the pullback equivalence on points. Its image contains the
conjugate of every point of the split torus. Indeed the original point
fixes the toral vector by `toralVector_fixed`, so the conjugate fixes the
value of the section by `ActionStabilizer.fixed_iff_conj_fixed`. The image
criterion `ActionStabilizer.mem_range_fibreInclusion_iff` gives the lift
through the stabilizer. The auxiliary lemmas `raw_inj` and `raw_exists`
express this directly on the underlying scheme maps used by `IsComparison`.

After evaluation at $x$, the comparison gives all character values of the
torus point corresponding to the conjugate. These values determine that
point by `SplitCharacterPoint.ext_of_isSplitTorus`, giving injectivity.
Conversely any homomorphism from the character lattice to the units of $A$
is realized by specializing `SplitCharacterPoint.universalPoint` along the
induced map on the group algebra. Applied to the evaluation of a fixed
point, this yields a point whose conjugate lifts through the stabilizer.
The torus inclusion is monic, so the comparison of this lift has the same
character values at $x$ as the fixed point. `Cameral.evalPoint_injective`
then gives surjectivity. The same monomorphism and evaluation argument
shows agreement for any two comparisons.
