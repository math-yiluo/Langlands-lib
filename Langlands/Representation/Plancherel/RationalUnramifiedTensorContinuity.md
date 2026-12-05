# Continuity of polynomial operator families on tensor products

A polynomial operator family on the unramified characters
(`UnramifiedOperatorFamily.IsPolynomialOperatorOn`) sends each vector to a
finite sum `Σ bᵢ(χ) vᵢ` with regular coefficients `bᵢ`. Regular functions are
continuous on the unramified characters (`continuous_unramifiedRegularFunction`).
This module records the resulting continuity of matrix coefficients of tensor
products of such families along continuous paths of parameters, as used for
the continuity of the pole-cleared intertwining terms in Waldspurger, *La
formule de Plancherel pour les groupes p-adiques (d'après Harish-Chandra)*,
VI.4.1(ii), printed pp. 312–313 (`waldspurger-2003-plancherel`).

`Z` is a topological space and `y`, `y'` continuous maps from `Z` to the
unramified characters.

- `continuous_linear_polynomialOn`: for a polynomial family `f` on all
  unramified characters and a linear functional `Λ`, the function
  `z ↦ Λ(f(y z))` is continuous. It is `Σ bᵢ(y z) Λ(vᵢ)`.

- `continuous_tensorMap_polynomial`: for polynomial operator families `N₀`,
  `N₁` and a linear functional `Λ` on the tensor product of their targets, the
  function `z ↦ Λ((N₀(y z) ⊗ N₁(y' z)) t)` is continuous for every tensor `t`.
  By induction on `t` (`TensorProduct.inductionOn`): sums are clear, and on a
  pure tensor `a ⊗ b` the value is the finite double sum
  `Σᵢ Σⱼ rᵢ(y z) r'ⱼ(y' z) Λ(uᵢ ⊗ u'ⱼ)` given by the polynomial expansions of
  `N₀ a` and `N₁ b`.

- `continuous_tensorMap_polynomial_sum`: the same for the tensor
  `Σᵢ fᵢ(z) tᵢ` with finitely many continuous coefficients `fᵢ`, by linearity.
