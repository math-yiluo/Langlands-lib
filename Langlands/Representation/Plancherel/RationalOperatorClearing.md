# Clearing presentations of continued operator families

A continuation `p` of an operator family on an open set `Ω` of unramified
characters (`UnramifiedOperatorFamily.RationalOperatorContinuationData`)
records a global polynomial operator family `num` and a regular function
`den` that is nonvanishing at every point of `Ω`, with `num = den · A` on `Ω`.
The denominator is therefore nonzero as a regular function when `Ω` is
nonempty (for empty `Ω` the record allows `den = 0`). The continued operator
`num / den` is defined on the nonvanishing locus of `den`
(`regularRegion`). In Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, VI.4.1(ii), printed p. 312
(`waldspurger-2003-plancherel`), the intertwining operators are multiplied by
products of root factors that make them holomorphic. This module names the
corresponding relation.

- `UnramifiedOperatorFamily.IsClearing p c N`: for a regular function `c` and
  an operator family `N` on all unramified characters,

  ```text
  c(χ) · num(p)(χ) = den(p)(χ) · N(χ)   for every χ.
  ```

  Where `den(p)(χ) ≠ 0` and `c(χ) ≠ 0`, the continued operator at `χ` is then
  `c(χ)⁻¹ · N(χ)`.

- `isClearing_iff` unfolds the definition.
