# Prescribing odd real χ-data by one global character

Let \(L=K(\sqrt d)\) be a quadratic field extension of a number field
\(K\), and suppose \(L\) is a CM field. Choose distinct real places \(i\)
of \(K\) where \(d\) is negative and arbitrary integers \(m_i\). At these
places use the complex coordinates specified by `quadraticEmbedding`. Let
\(P\) be a finite set of finite places of \(L\) disjoint from its image
under the CM involution \(c\).

`exists_quadraticWeightRealization` produces a single Hecke character
\(\xi\) of \(L\) with all three properties of `QuadraticWeightRealization`.

* On idele classes, \(\xi(c(x))=\xi(x)^{-1}\).
* The character is unramified at every place in \(P\).
* At each selected real place its oriented component is the character
  \((z/|z|)^{2m_i-1}\).

`exists_quadraticOddAngular` takes \(P=\varnothing\). The choice \(m_i=1\)
prescribes the angular character of weight one in the specified coordinate.
For general \(P\), unramifiedness at \(w\in P\) also forces
unramifiedness at \(c(w)\). Indeed, conjugation carries the integral
units at \(w\) onto those at \(c(w)\), and inversion preserves
triviality on this subgroup. The construction prescribes no further
finite components.

## Construction and comparison

`quadraticExponents` assigns the exponent \(m_i\) to the representative
embedding at the corresponding complex place if it agrees with the chosen
orientation, and \(1-m_i\) otherwise. Injectivity of `quadraticPlace`
allows these assignments simultaneously. Put exponent one at all remaining
representatives. `pairedInfinityType` gives each conjugate embedding the
complementary exponent. There are no real embeddings of a CM field, so
the resulting type is pure of weight one. The double change of exponent in
the reversed orientation yields \(m_i\) at the specified embedding.

Apply `Langlands.Global.cmHalfWeightCharacter` to this type and \(P\).
Its twisted infinity formula gives the claimed components by
`quadraticReal_eq_oddAngular`. This uses the CM involution of \(L\) in the
global condition and requires no identification of that involution with
the nonidentity element of \(\operatorname{Gal}(L/K)\).

For every realization, `isChi` gives the sign restriction and
`inverse_restriction` identifies the comparison family with `oddTorus`,
the inverse restrictions of the prescribed angular characters.
`central` gives value \(-1\) at the central involution of each local torus.
For a finite family, `square` evaluates the squared complementary product
of `RealProductQuadraticHecke` on every principal lift by this family.
For a nonempty finite family, `comparison_iff` proves it is the unique
continuous character family giving that squared product on all lifts of
the regular samples in any joint finite-place neighbourhood as in
`quadraticSampleComparison_iff`. The sampling places are places of \(K\)
and need no relation to \(P\).
