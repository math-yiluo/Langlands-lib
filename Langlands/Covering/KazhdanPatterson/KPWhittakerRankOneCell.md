# Simple-root Gauss decomposition on the open Whittaker cell

The map `kpWhittakerSimpleRoot` lifts the upper simple-root subgroup into
the split Whittaker subgroup. It is continuous and takes addition to
multiplication. The Whittaker character on its value at \(a\) equals
\(\psi(a)\), since the projected transvection has one potentially
nonzero entry on the first superdiagonal.

Let \(g\) project to the simple transposition at \(i\), and let \(w\)
project to the reversal permutation. Write \(u_i\) for the corresponding
upper root lift and \(q\) for an element of the Whittaker subgroup.
For \(t\in F^\times\), `kpSimpleGauss_openCell` gives
\[
g^{-1}u_i(t)w^{-1}q
=u_i(t^{-1})\,a_i(t)\,w^{-1}u_{\operatorname{rev}(i)}(t^{-1})q ,
\]
where \(a_i(t)\) is the lifted diagonal factor
`kpSimpleWhittakerGaussFactor`. The proof uses the covered Gauss
decomposition followed by conjugation by \(w\), which takes the lower
simple-root lift to the reversed upper simple-root lift.

`kpBorelInduced_eval_simpleGauss_openCell` applies the actual
covariance of normalized Borel induction. The upper factor on the
left acts trivially, and the diagonal factor acts by `kpBorelInducing`.
`kpJacquetIntegrand_simpleGauss_openCell` then computes the
inverse-character weight. The translated integration variable
\(q'=u_{\operatorname{rev}(i)}(t^{-1})q\) has weight
\(\theta((q')^{-1})=\psi(t^{-1})^{-1}\theta(q^{-1})\), so the change
of variable contributes the factor \(\psi(t^{-1})\).

## Provenance

The formula is a pointwise consequence of the covered transvection
identities and normalized covariance. The rank-one Whittaker
calculation in Kazhdan and Patterson, *Metaplectic forms* (1984),
§I.3, proof of Lemma I.3.3, printed pp. 80–83, uses a simple-root
intertwiner on the open-cell functional. The module supplies the
covered group and integrand identities for such a calculation.
