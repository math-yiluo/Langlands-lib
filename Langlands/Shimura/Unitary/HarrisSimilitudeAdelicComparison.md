# The real and finite factors of the Harris similitude scheme

`isScalarTower_rat` is a small algebraic fact used with this
comparison: if \(A\) is an algebra over a field \(F\) and both carry
\(\mathbb Q\)-algebra structures, then \(\mathbb Q\to F\to A\) is a scalar
tower, since a ring homomorphism out of \(\mathbb Q\) is unique.

`HarrisSignatureCharts.realSimilitudesHomeomorph` identifies the real
points `σ.Points ℝ` of the rational involution with the real Harris matrix
group `HarrisRealGroup`. Its underlying map is the involution-preserving
matrix chart `realSimilitudesEquiv` for a basis of \(A\) over \(E\). In
finite dimension both the chart and its inverse are continuous for the
module topologies, hence so are the induced maps on units.
`realSimilitudesHomeomorph_diagonal` shows that it sends the diagonal
image of a rational similitude to its value under the chart map
`rationalMap`.

For the rational group scheme `D.rationalGroupScheme`,
`finiteHomeomorph` is the coordinate point homeomorphism
`affinePointsHomeomorph` on finite-adelic points.
`harrisAdelicHomeomorph` writes the full adelic points as the product of
the real Harris group and the finite-adelic similitudes. It uses the
splitting of the adele ring of \(\mathbb Q\) into infinite and finite
parts. The infinite adele ring of \(\mathbb Q\) is the completion at its
unique infinite place, identified with \(\mathbb R\), and this ring
isomorphism moves infinite-adelic points to real points continuously in
both directions. `harrisAdelicHomeomorph_snd` records that the finite
coordinate is `finiteHomeomorph` applied to the finite component.

`harrisRationalPointEquiv` identifies rational similitudes with rational
scheme points. `harrisAdelicHomeomorph_rational` shows that the principal
adelic point of a rational similitude \(\gamma\) goes to the pair
consisting of `C.rationalMap γ` and the finite-adelic diagonal image of
\(\gamma\). The proof uses functoriality of scheme points in the
coefficient ring, uniqueness of \(\mathbb Q\)-algebra maps out of
\(\mathbb Q\), and `realSimilitudesHomeomorph_diagonal`.
