# Proof of the torus criterion for Lie regularity

Choose the closed subgroup representing the centralizer. Uniqueness of representatives identifies it with the given torus $T$. The tangent factorization `Lie.elementCentralizerTangentFactor` lifts $X$ to $\operatorname{Lie}(T)$. If $T$ factors through a larger torus $S$ in $G$, this lift maps to a lift of $X$ in $\operatorname{Lie}(S)$. Thus $S$ centralizes $X$ and factors back through $T$. The two maps are inverses by monicity. This proves maximality.

Over the separable closure, `rootValue_ne_zero` applies to this maximal torus and the lift of $X$ because the torus represents the full centralizer. Then `lieDiscriminant_ne_zero` gives the other conjunct of `RegularTorus`. The converse simply retains the torus representing the centralizer.

For the forward implication under scalar extension, base change the representing map and compose with the automorphism. The centralizer pullback identity for the inverse automorphism verifies representability. Connected reductivity persists under field extension, so the criterion just proved applies there. For the reverse implication use `toralCentralizer_of_extension` to descend the torus property and apply the criterion over the original field.
