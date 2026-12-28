# Evaluation for an individual descent triple

`DescentIndividualStatement` derives `Torus.Individual`, the comparison
immediately before summation over \(J(H)\), from the individual inputs
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.5.8–5.9, pp. 830–832.

`coefficient` and `transfer` separate the scalar `mwCoefficient` from
the map on tests in `Expansion.weighted`. For the principal term they
are one and the identity. `Factors` requires the identification of the
source centralizer Weyl group with the Weyl group of \(\bar H\), the
Tamagawa expression for the coefficient times the outer order, and
the evaluation on p. 830 before inserting the coefficient. Here `τ'`
denotes the ordinary Tamagawa number of \(G'\). The modified number
is `τ' * vol⁻¹`. The determinant, ambient Tamagawa number, common
covolume and two component counts are the arguments of
`Tamagawa.descentConstant`.

The nonstandard row is ordered as
\((\bar H_{\rm SC},G'_{\epsilon,\rm SC})\). Its membership in the
matching germ space and good places are part of the row data. The
bound is strictly below the dimension of the original simply connected
group. The induction hypothesis is `Presentations.Below` at that
dimension for the given global selection of presentations.

`Product.Laws` uses a stable distribution supported at the identity
germ. It agrees on tests with the Haar-normalized first evaluation
of the row, and its composition with the pullback from \(\bar H\)
is the stable unipotent distribution divided by \(\tau(\bar H)\).
These are stability and the specialized covering comparison of VII.4.6.
The remaining hypotheses specify products for \(c[d_V]\) and
\(\delta_j[d_V]\) and finite sums of products for the regular evaluations
near the identity. On each product component the local expansion runs
over the relevant local double classes. The global comparison sums over
the corresponding profiles, with the same normalization for all triples.

The coefficient identities, bound, nonstandard presentation, local
expansions, support and covering comparison are inputs. This statement
performs the scalar cancellation, nonstandard substitution, passage from
local to global sums and evaluation on the germ.
