# Banach extensions for the principal series of `GL_n(ℂ)`

The declaration is in `Langlands.NormalizedIntertwining.Archimedean`. The module states a proposition and does not prove it.

## Statement

`ComplexPrincipalSeriesBanachExtensionStatement.{uE}` is the `Prop`

```
∀ (n : ℕ) (ds : List ComplexCharacterData), ds.length = n →
  PrincipalSeriesBanachExtension.{uE} ℂ n (complexPositionCharacter ds)
```

Here `ComplexCharacterData` (in `Langlands.LocalFactor.Archimedean`) bundles a continuous character `z ↦ (z/|z|)^m |z|^(2s)` of `ℂˣ`, and `complexPositionCharacter ds` places the `i`-th character of `ds` at diagonal position `i`. The principal series `principalSeries ℂ n (complexPositionCharacter ds)` is the Library's `complexStandardModule n ds`, the module of the Langlands quotient theorem `complexLanglandsQuotient`.

`PrincipalSeriesBanachExtension ℂ n χ` (module `PrincipalSeriesBanachExtension`) says: for every complex Banach space `E : Type uE` with a jointly continuous representation `R` of `GL_n(ℂ)`, every complex-linear map `f` from the `U(n)`-finite functions of `principalSeries ℂ n χ` into `DerivativeSmoothVectors (matrixModel ℂ n) R` that is a `(𝔤, K)`-intertwiner (`IsSmoothGKIntertwiner`) extends to a complex-linear map `T` from all smooth functions of `principalSeries ℂ n χ` to `E` that intertwines right translation with `R` and satisfies `‖T h‖ ≤ C · B` whenever `B` bounds `|R(X_1) ⋯ R(X_l) h|` on `U(n)` for each word `[X_1, …, X_l]` of a finite set of real matrix directions.

The statement is universe-polymorphic in the universe `uE` of the Banach space.

## Source

This is the Casselman–Wallach theorem for the minimal principal series of `GL_n(ℂ)`, in the form recorded by `PrincipalSeriesBanachExtension`. It follows Bernstein–Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, arXiv:0812.1684v3, registered as `bernstein-kroetz-2014-smooth-frechet-globalizations-arxiv-v3`: Theorem 10.6 (PDF p.45), uniqueness of the smooth Fréchet globalization of moderate growth of a Harish-Chandra module, and Proposition 11.2 (PDF pp.46–47), the lifting of `(𝔤, K)`-maps into the `K`-finite vectors of a smooth representation of the Schwartz algebra to continuous `G`-maps. For the continuous characters of `ds`, the smooth principal series with the seminorms `h ↦ sup_{U(n)} |R(X_1) ⋯ R(X_l) h|` is a smooth Fréchet representation of moderate growth whose `U(n)`-finite vectors are the given Harish-Chandra module; the smooth vectors of `E` form a smooth representation of the Schwartz algebra. The continuous `G`-map of Proposition 11.2, followed by the inclusion of the smooth vectors into `E`, is the map `T`, and its continuity on the Fréchet space gives the bound.
