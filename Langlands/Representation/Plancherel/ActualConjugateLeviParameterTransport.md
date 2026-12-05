# Transport of unramified parameters between two conjugates of a Levi

Let `χ` be a cocharacter of `G` and `g₀`, `g` rational points. The parameter
schemes of the conjugate cocharacters `g₀ χ g₀⁻¹` and `g χ g⁻¹`
(`DynamicOppositeStandardIntertwining.parameterScheme`) are both isomorphic to
the parameter scheme of `χ` by conjugation (`parameterConjugationIso`). In
Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)*, VI.4.1(ii), printed pp. 312–313
(`waldspurger-2003-plancherel`), one root factor attached to the parameter
`λ` serves for all Weyl elements; this module transports regular functions of
the parameter between two conjugates.

- `conjugateParameterIso χ g₀ g`: the isomorphism of parameter schemes from
  the conjugate by `g₀` to the conjugate by `g`, the inverse of the conjugation
  isomorphism for `g₀` followed by the one for `g`.

- `transport_conjugateParameter`: transport of unramified characters along
  `conjugateParameterIso χ g₀ g` (`rationalUnramifiedCharacterTransport`)
  sends the conjugate parameter of `y` for `g₀`
  (`ActualConjugateLeviTwist.conjugateParameter`) to the conjugate parameter
  of `y` for `g`. Both are restrictions along composites of the inverse
  conjugation isomorphisms, which agree (`rationalUnramifiedCharacterRestrict_comp`).

- `regularTransport_conjugateParameter`: for a regular function `Q` on the
  unramified characters of the conjugate by `g₀`, its transport to the
  conjugate by `g` (`rationalUnramifiedRegularFunctionsEquiv`) takes at the
  conjugate parameter of `y` for `g` the value of `Q` at the conjugate
  parameter of `y` for `g₀`.

- `unitaryParameter_unitaryConjugateParameter`: the unramified character
  underlying the unitary conjugate parameter of a unitary `y` is the conjugate
  parameter of the unramified character underlying `y`. Both sides agree as
  continuous homomorphisms at every point.
