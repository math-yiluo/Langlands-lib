# Field independence of the translated joint height law

`TranslatedLawStatement` states that the translated joint law of
`FacetTranslatedMean` is the same for matching data over two non-archimedean
local fields \(F\) and \(F'\) with the same residue field. The module states
this and does not prove it.

## The statement

The data are the following, over \(F\) and over \(F'\) with the same
combinatorial input:

- inherited realizations `Y`, `Y'` of the transport `t` and enclosing
  realizations `Y₀`, `Y₀'` of the transport `t₀`;
- compacts `U`, `U'` at a common residual group `Z` of the position `v`, with
  inclusions `i`, `i'` into compacts `U₀`, `U₀'` at a common residual group
  `Z₀`, whose coordinates restrict (`Y₀.f.Restricts Y.f i.sub i.j` and the
  same over \(F'\));
- parabolics `J`, `J'` with the same Levi roots `T` and the same roots `q`;
- integral points `n`, `n'` of the two groups whose images in the enclosing
  groups move `v` to a position `v'` with the same grade isomorphisms `τ₀`
  (`Chart.GradedMotion Y₀.f v v' (rationalPoints.map i.j n) τ₀` and the same
  over \(F'\)).

The hypotheses on the residue characteristic, the rank, invariance and
positions are those of the other descent statements of this family, for
example `FaceAverageStatement`. The conclusion is that for every height
\(H\) and every permutation \(\sigma\) of the enclosing grade,

\[
 \operatorname{vol}(K)^{-1}\operatorname{vol}\{x \in K : H_Q(n x) = H,\ \rho(x) = \sigma\}
 =
 \operatorname{vol}(K')^{-1}\operatorname{vol}\{x \in K' : H_{Q'}(n' x) = H,\ \rho'(x) = \sigma\},
\]

that is `J.translatedMass U i d n H σ = J'.translatedMass U' i' d n' H σ`.
Here \(K\) is the compact of `U`, \(H_Q\) the height of `J` and \(\rho\) the
permutation of the enclosing grade at `v` induced through `i`.

## Origin

The statement is used in the cell computation of Waldspurger,
*Endoscopie et changement de caractéristique, intégrales orbitales
pondérées*, §5.3(3)–(9). There an element of the Levi is decomposed as
\(q\,y\,n\) along double cosets, with \(n\) running over integral
representatives. The averaged test of §5.3(6) at the cell of \(n\) is then
a mean for the law of \((H_Q(n x), \rho(x))\) on the original compact. The
descent compares this test in both fields, and so needs the translated law
to agree there.

For \(n = 1\) the translated law is `outerMass` (`translatedMass_one`), and
the equality of these untranslated laws in both fields is a clause of
`HeightLawStatement` (`FacetHeightLaw`). Its last clause compares the
translated law of the height alone, `J.mass U n H`, for an `n` that carries
the bounds of `v` to those of `v'` in the chart of `Y` and has prescribed
valuation height. `TranslatedLawStatement` adds the permutation of the
enclosing grade. The motion of `n` is taken in the enclosing chart, where
the cell decomposition of §5.3 provides it, and `n` is integral.
