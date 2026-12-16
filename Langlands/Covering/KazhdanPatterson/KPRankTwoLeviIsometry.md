# The norm-one Levi action on weighted restrictions

`leviIsometry` acts on the ambient complex $L^2$ space for `inducedL2Measure` by precomposition with $(k,[m])\mapsto(k,[ma])$, for $a\in M(\mathbb A)^1$. Here $M(\mathbb A)$ is commutative and the coordinate weight $\beta$ is continuous. The action is used to diagonalize Levi translation on inducing forms.

The chosen Haar measure on the Levi is right invariant by commutativity. Hence the right shift preserves the unweighted measure on the product with $M(F)\backslash M(\mathbb A)$. The density factors through rational cosets and the character logarithm does not change under multiplication by $a$. The same holds for the modulus. `measurePreserving_leviShift` transfers measure preservation through the density by testing against measurable nonnegative functions.

The resulting linear isometries satisfy the identity and multiplication laws by composition of right translations. `leviIsometry_restriction` identifies the image of an almost-everywhere Iwasawa restriction of a left parabolic-quotient invariant function with the restriction of `leviShift` of that function. Rational invariance permits any representative of the shifted coset, and commutativity moves $a$ to the left.
