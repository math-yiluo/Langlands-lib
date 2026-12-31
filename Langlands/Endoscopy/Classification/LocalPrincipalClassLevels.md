# Matching the strict coset tests with the principal levels

`PrincipalData.transport_row` works at one power $n$ on a single
ambient row $R$. It takes the chosen list of Levi rows $L_{bj}$, the
source maps $\iota_{bj}$, both class covers and the scalar identities
$$
\Delta_R(\iota_{bj}y)=\chi(b)^n\Delta_{L_{bj}}(y).
$$
It returns these identities together with `Descent.Pairs` on each
contributing coset. All twisted source indices across the labels enter
one comparison, with the relation given by the source maps. For each
ordinary label the separate comparison uses the whole list for that label.
This form accepts the scalar law directly, including when it comes from
a central family. The strict orbit statements in the two group universes
are explicit parameters.

For an ordinary level the inverse image of the level under the chart
equals the specified Levi level by the diagonal equation.
`Ordinary.Constant.root_eq` identifies the chart root with the ordinary
half modulus. Its inverse is the scalar in the lifted coset test.

For a twisted cut, the ambient subgroup is defined in matrix coordinates
and pulled back by the inverse target isomorphism. Compactness is
preserved under the homeomorphism. The diagonal equation again identifies
the inverse image in the Levi, and `CutLevi.root_eq` identifies the
weight using involutivity of the twist. The auxiliary calculation
`change_coset` compares the function values after pullback. The mass of
the matrix subgroup for the mapped measure equals the mass of its
preimage. The modular character is preserved by the continuous group
isomorphism, and membership in the translated subgroup is preserved by
the group law.

These identities allow `ClassCover.pairs` to be applied in the two
coordinate systems with the original levels. The ordinary projected
label is standard by `signs`, so its Haar invariance hypothesis applies.

`PrincipalData.ScalarClasses.transport` takes the levels and compactness
witnesses from `ScalarClasses` and applies `transport_row` to every row
for every power beyond the given bound. It uses the original choices of
lists and source maps, and yields `CosetTransport` with the same bound.
