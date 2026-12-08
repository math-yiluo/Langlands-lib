# Local factorization of the regularized weak inner integral

`commonLeviRegularizedWeakLocalFactorization` proves
`CommonLeviRegularizedWeakLocalFactorizationStatement` under the hypotheses
of that statement. It formalizes the common-Levi local factorization in
Waldspurger, *La formule de Plancherel pour les groupes p-adiques d'après
Harish-Chandra*, VI.4.1(ii), pp. 311–313.

The proof applies `commonLeviRegularizedWeakLocalFactorizationReduction` to
three inputs.

- `commonLeviRegularizedWeakIntertwiningExpansion` gives the expansion of
  the regularized inner integral into a density-weighted sum over Weyl
  classes for almost every orbit point and every positive regularization
  parameter.
- `commonLeviRegularizedWeakPoleData` supplies a neighborhood of the
  given orbit point, a positive parameter cutoff, and compatible root
  factors for the density and the shifted intertwining terms. In
  `exists_zeta_factorization_of_poleData` the reduction uses
  `ζ_w = ∏ j, (ℓ_j / f_wj)^e_j` and `y_w = h * g_w`, where `ℓ_j` and
  `f_wj` are the unshifted and shifted factors, `h` is the continuous
  factor of the density, and `g_w` is the pole-cleared intertwining term.
  The root ratio bound controls ζ, and continuity of `h` and `g_w`
  gives continuity of y up to parameter zero.
- `commonLeviRegularizedWeakIntertwiningLimit` identifies the right limit of
  the density-weighted Weyl sum. On a set of full measure in the
  neighborhood, the unshifted factors are nonzero and the shifted factors
  tend to them, so each ζ tends to one. Uniqueness of the right limit
  identifies the sum of the values of y at zero almost everywhere with
  the Weyl comparison sum scaled by γ(G|M)c(G|M)².
