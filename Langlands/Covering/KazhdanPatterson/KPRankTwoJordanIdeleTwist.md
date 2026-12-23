# The idèle character in the Jordan integral

Write $B_a$ for `jordanScalarSymbol` and $S(t)$ for the diagonal matrix in `jordanSection`. Restricting $B_a$ to $S$ gives `jordanIdeleSymbol` $b_a$. The multiplier for an anti-genuine test with faithful coefficient character $\varepsilon$ is `jordanIdeleTwist`
\[
  \chi_a(t) = \varepsilon(b_a(t))^{-1}.
\]
These are internal constructions for keeping track of the scalar lift under the Jordan change of variables.

The positive section `splitIdele` takes values in the $n$th powers by division of its real argument by $n$. For $t=\det g$, the determinant of $S(t)g^{-1}$ is the square of a value of this positive section, hence an $n$th power. Thus `jordanScalarSymbol_det` gives $B_a(g)=b_a(\det g)$. Applying this to a rational diagonal matrix proves triviality on principal idèles. The coefficient group has exponent dividing $n$, so $b_a$ is also trivial on the positive section. The complex character is continuous by the continuity of the section and the locally constant scalar symbol. Its values have norm one since their $n$th powers are one.

For $a=x^n$, triviality of the full scalar symbol gives $\chi_a=1$. Conversely, if $\chi_a$ is trivial on norm-one idèles, multiply any determinant by the positive section at the negative of its logarithmic norm. The result has norm one and the same character value. Faithfulness of $\varepsilon$ and the determinant formula then give $B_a=1$, so $a$ is an $n$th power. In particular `jordanIdeleTwist_nonpower` produces a norm-one idèle with nontrivial multiplier for every nonpower scalar.
