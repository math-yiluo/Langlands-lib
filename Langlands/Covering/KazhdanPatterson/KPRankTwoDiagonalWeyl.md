# Weyl action on the diagonal idèles of the ordinary Borel

`diagonalComponent` evaluates an adelic Levi character on one coordinate of
`diagonalLevi`. The product of these two components recovers the character.
When the components agree, `diagonalComponent_det` expresses the character
on every adelic Levi point as that common character of the determinant.

The matrix of a rational Weyl representative has either two nonzero diagonal
entries or two nonzero antidiagonal entries, by the two-by-two determinant
formula. In the equation
$w\operatorname{diag}(y)=\operatorname{diag}(x)w$, any nonzero entry
$w_{ij}$ is a unit in the adèles because it comes from the ground field.
Thus $y_j=x_i$. `diagonalLevi_weyl_cases` applies this to the adelic
conjugation formula and uses surjectivity of `diagonalLevi`. This proves
that one permutation works simultaneously at all places.

`weylParameter_eq_of_diagonalLevi` shows that equality of the two actions
on diagonal idèles implies equality of the Weyl parameter maps. It uses
`weylParameter_power` and separation of complex parameters on the positive
split component from `eisensteinPositiveParameters`. Opposite signs on the
relative line give different parameter maps by evaluation at the constant
coordinate one.

For two different parameter maps, `exists_distinct_weylCharacter` separates
the transported characters on the norm-one Levi if the component characters
differ and the original character is trivial on the canonical split subgroup.
Indeed, each Weyl isomorphism preserves that subgroup, so equality on the
norm-one group would give equality on the entire Levi. The two actions must
then give the same character despite exchanging the two coordinates relative
to each other. Varying the first coordinate alone contradicts the hypothesis.
