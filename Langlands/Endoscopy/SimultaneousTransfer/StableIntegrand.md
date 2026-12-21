# Uniform equality of the auxiliary integrands

The inverse image of the projected neutral subgroup in the acting group upstairs equals the rational stabilizer of the regular lift. One inclusion is the fixing property in `Auxiliary.Projection`. For the other, the full centralizer of the lift is a torus. Its projection factors through the scheme centralizer downstairs by compatibility of the twists, and through the identity component by connectedness. Taking rational points gives the inclusion. Surjectivity on rational points and equality of stabilizers on the slice now give `Same.neutral`.

For a test function, let $C$ be the compact set supporting it downstairs and $D$ the bound from `compact_orbit` at $p$. If the integrand at $p$ or at a sufficiently close point of the slice is nonzero, then the projected orbit at $p$ lies in $C\cup D$. Properness of the semisimple orbit at $p$ gives a compact set on the quotient covering all such cosets. The quotient map is an open surjection, so a compact set of representatives suffices.

On this compact set, joint continuity of the action and local constancy of the test give equality in a common neighborhood of $p$ by the tube lemma. Both orbit maps descend to the same quotient by `Same.neutral`, so equality holds on every represented coset. Elsewhere both integrands vanish. This proves `integrand_near`.
