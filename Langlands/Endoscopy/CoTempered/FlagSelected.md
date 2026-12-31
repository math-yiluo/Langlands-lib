# From the rational comparison to the selected summand

For the refined compact packet model of AGIKMS, Theorem 6.5.1 (p. 114), this module takes `WeylDiagram.UnitEquation` for that same Weyl diagram, bottom family and identification. The rational tensor calculation in `FlagEquation` is one source of such an equation, once the inducing coordinates are identified.

`paired_image` uses the prescribed normalized operator in binary coordinates and the induced extension on arbitrary sections. It conjugates the paired map on the original induction into the paired map at the zero fiber. `pairedEquiv` transports the latter equivalence back to the original induction, so its inverse is available on the entire module.

`selected` uses the image inputs, the general linear pieces acting trivially and the specified middle action to apply the selected standard module result of Lemma 6.4.3. The selected image contains a nonzero vector because the marked irreducible is nonzero and its inclusion is injective. The restricted top action multiplies by a nonzero character value or by one, so this vector supplies the nonzero test for the unit equation. Transport through the two section equivalences gives the equation on the whole sorted induction with the original bottom continuation. At even length the selected embedding is surjective, giving the top identity on every vector.

`starScalar` yields the equivalence with the scalar condition of Corollary 6.5.2 for these very maps. The corollary test still needs the arithmetic equation. The input conditions here include the match to the packet model and the selected image and middle action inputs, and no arithmetic evaluation is made.
