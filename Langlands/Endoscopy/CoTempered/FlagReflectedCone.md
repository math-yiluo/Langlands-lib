# Reflection of strict convergence directions

In the compact adjunction for the upper comparison of AGIKMS, Theorem 6.5.1, the two ordered integrals are evaluated at \(x\) and \(-\overline{x}\). This module gives a criterion for strict directions of their rational convergence regions to correspond. It uses the root test of `mem_parabolicPointUnramifiedIntertwiningRegion` and the mixed coordinates of `FlagCone`.

`FlagCone.form` is the character form induced from the presentation's ambient relative Weyl group. The datum `ambient` remembers the maximal split torus, its embedding, and the map into it from the split component. Equality of these data implies equality of the two forms by unfolding, independently of the positive systems and the parabolic subsets.

`Strict` tests a mixed twist against the zero threshold. `strict_iff` expresses this as positivity of the form evaluated on `realPart` and each relative root positive for the first defining cocharacter and negative for the second. `evaluate` computes `realPart` against a pure tensor using the norm on a uniformizer cocharacter. The resulting sum of real coordinates times lattice pairings is independent of the parabolic. Thus `realPart_reflected` follows by negating the real coordinates and using the perfect pairing.

For two presentations on the same embedded Levi with equal forms, `reflected` applies the forward inequality to the negative of a reverse separating root. Negation preserves the relative root set of the split subtorus. The two signs cancel by bilinearity. Under the finite-index spanning and diagonal pairing conditions on the chosen axes, `exists_strict` uses nondegeneracy of the Weyl form and `Valuations.meets_cone` to find a mixed strict direction. No absolute convergence at threshold zero is asserted.
