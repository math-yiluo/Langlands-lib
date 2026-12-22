# Inducing a comparison of smooth vectors

The multiplicativity argument in AGIKMS, arXiv:2410.13504v3, §2.6, pp. 52–53, uses a realization of the inducing representation inside a principal series. `InducingMap` isolates the part needed to lift source sections to a refined induction. It takes a linear map $j$ from the smooth vectors of the original inducing representation $\sigma$ to the smooth induction from $A$ inside the zero Levi of $P$. Its identity at $m$ expresses equivariance after evaluation at $1$,
$$
  j(\sigma(m^{-1})v)(1)=j(v)(m).
$$
The construction assumes continuity of $F\mapsto j(F(1))(1)$ for the smooth induction topology at the given parameter. It does not require a bounded map on the inducing Hilbert spaces.

`value` uses `smooth_eval` to regard $F(g)$ as a smooth vector. The lifted section is
$$
  H(g)=j(F(g))(1).
$$
To prove smoothness, express this as the evaluation of a left translate of $F$ by a fixed continuous map. Apply the finite seminorm bound for that map and `coverTranslatedSectionEvaluation_smooth_bound`. Equivariance gives `read_mul`, the identity $H(gm)=j(F(g))(m)$. For the refined transformation law, split the torus exponent and the nilradical element into inner and outer factors. The inner nilradical lies in the zero Levi of $P$, so commutes with the outer split torus. The outer factors act by a scalar on $F$ and hence on $H$. Apply the transformation law of $j(F(g))$ to the inner factors. The parameter and half-root-sum formulas for refinement combine the two exponentials.

`sectionLift` packages the result as a linear map. `level` identifies each inner section with $j(F(g))$. Thus compatibility with the inner Whittaker form and the compact test averages on smooth inducing vectors gives `InducingTests.Lifts` by substitution, as proved in `InducingMap.lifts`. Existence of $j$, continuity of the indicated evaluation and the two inner identities are hypotheses.
