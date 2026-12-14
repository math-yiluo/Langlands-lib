# Highest weight tests for compact representations

Fix a compact Cartan in a connected real reductive group and a positive system. `exists_compactHighestTest` constructs a finite-dimensional module of the compact pair with irreducible differential and a nonzero highest vector at each dominant analytically integral compact weight.

The finite-dimensional Lie algebra existence theorem supplies a highest vector. The restriction `cyclicCompactAction` to its cyclic span has a simple quotient in which the image of the vector is still nonzero and cyclic. The quotient map preserves the highest weight equations, so integration of the cyclic action gives the desired compact module.

Conversely, `dominantIntegral_of_compactHighest` uses analytic integrality of occurring weights. Reflection in any compact positive root preserves weight multiplicities. Apply the highest weight bound for the chamber grading to the reflected weight. Since the root has positive grade, the coroot evaluation is nonnegative, giving dominance.

Finally `compactHighest_eq_bot_of_not_dominantIntegral` applies this argument to the finite-dimensional irreducible subrepresentations of a locally finite compact representation with compatible differential. The highest vector induction principle then gives vanishing of the entire highest space outside the dominant integral weights.
