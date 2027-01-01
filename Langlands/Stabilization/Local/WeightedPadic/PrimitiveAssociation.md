# Comparing inductions of associated discrete supports

`Induced` collects finite length, normalized-exponent temperedness, unitarizability and algebraic semisimplicity. For an irreducible square-integrable representation of the Levi, `induced_discrete` obtains these properties for normalized induction. It uses `squareIntegrableNormalizedTempered` on the quotient by the full center and preservation of temperedness and finite length. Reductive unimodularity supplies an invariant form on the coefficient representation. The modular character identity for a root presentation and compactness of the parabolic quotient give the induced positive form. The admissibility in the tempered predicate then gives algebraic semisimplicity.

Let \(e\) be an automorphism of the ambient group and \(\beta:M_P\to M_Q\) an isomorphism of Levi groups whose composite into the ambient group agrees with \(e\) after the first embedding. Suppose \(\sigma\) is discrete and a linear equivalence intertwines it with \(\delta\circ\beta\). Then `associated_iso` gives an isomorphism
\[
 i_P\sigma \simeq (i_Q\delta)\circ e.
\]

First pull the second parabolic back along \(e\) and parametrize its Levi by \(\beta\). Its Levi now has the same embedding as the first one. With coefficient \(\sigma\) on both sides, `change_class` gives equality of exact classes. The two inductions are semisimple, so `iso_of_class` gives an actual isomorphism. Induce the supplied coefficient equivalence and use `leviInductionFunctor_obj_pullback_eq` and the ambient pullback comparison of `PrimitiveSymmetry` to identify the result. In `conjugate_iso` the ambient automorphism is inner. The action of the conjugating point identifies the pullback with the original representation. These are internal comparisons of the full representations, also when they are reducible.
