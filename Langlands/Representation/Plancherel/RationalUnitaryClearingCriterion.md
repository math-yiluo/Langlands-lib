# A density bound criterion for clearing unitary poles

This module isolates the estimate behind the pole clearing of Waldspurger, *La
formule de Plancherel pour les groupes p-adiques (d'après Harish-Chandra)*,
VI.4.1(ii), printed p. 312 (`waldspurger-2003-plancherel`). There the density
`µ` vanishes along each root hyperplane to an even order `n(α)`, and
multiplying an intertwining operator by `Π⟨λ, α̌⟩^{n(α)/2}` makes it
holomorphic. The argument of Corollary V.2.3, printed p. 294, gives this. The
statements below split it into two steps that refer only to a regular function
`Q` and to a presentation `n / d` of the density. The second step can then be
used for every family whose norm is governed by the same density.

The setting is a connected reductive group scheme `G` over a nonarchimedean
local field, with its regular functions `R` and unramified characters `X` on
`G(F)`. `Xu` is the compact group of unitary unramified characters. Operator
families are maps `X → (V →ₗ[ℂ] W)` into a normed space `W`. Such a family is
polynomial if every vector gives a regular `W`-valued function
(`IsPolynomialOperatorOn`).

## Results

- `unitary_le_of_dense`: an inequality between two continuous real functions
  on `Xu` that holds on a dense set holds everywhere. The set where it holds
  is closed.

- `exists_sq_bound_of_clearing`: let `U · Q · N = b · N₁` with `N₁`
  polynomial and `U` without zeros on `Xu`. Let `N` satisfy, on a dense set of
  unitary parameters where `b ≠ 0`, the norm identity

  ```text
  |n| ‖N v₀‖² = c |d| |b|² σ(v₀)
  ```

  with `c > 0` and `σ(v₀) > 0`. Then there is `C ≥ 0` with
  `|Q|² |d| ≤ C |n|` at every unitary parameter.

  Proof. Square the norm of the clearing identity applied to `v₀` and insert
  the norm identity. Cancelling `|b|² ≠ 0` gives

  ```text
  |Q|² |d| · c σ(v₀) |U|² = |n| ‖N₁ v₀‖².
  ```

  On the compact group `Xu` the continuous function `‖N₁ v₀‖` is bounded by
  some `M`, and `|U|` has a positive minimum `m`. So
  `|Q|² |d| ≤ M² / (c σ(v₀) m²) · |n|` on the dense set, hence everywhere by
  `unitary_le_of_dense`. Compactness of `Xu` comes from the canonical
  coordinates `rationalCanonicalUnitaryUnramifiedCharacterCoordinates`.

- `exists_unitaryPoleClearing_of_sqBound`: let `|Q|² |d| ≤ C |n|` at every
  unitary parameter. Let `N'` be a polynomial family whose denominator `b'`
  has a unitary pole factorization `f'`. Assume that on a dense set of unitary
  parameters where `n ≠ 0` it satisfies

  ```text
  |n| ‖N' w‖² = c' |d| |b'|² σ'(w)
  ```

  with `c' ≥ 0` and `σ' ≥ 0`. Then there is a polynomial family `N₂` with

  ```text
  (remainder of f') · Q · N' = b' · N₂.
  ```

  So `Q · N' / b'` is regular wherever the remainder of `f'` is nonzero, in
  particular at every unitary parameter.

  Proof. On the dense set, multiply the norm identity by `|Q|²`, use the
  bound, and cancel `|n| > 0`. This gives
  `|Q| ‖N' w‖ ≤ √(C c' σ'(w)) |b'|`. So `Q · N'` has a cleared unitary bound
  with denominator `b'` (`hasClearedUnitaryBound_of_dense`). Then
  `exists_polynomial_operator_quotient_of_unitary_pole_list` divides
  `Q · N'` by the product of the unitary poles of `f'`. That gives `N₂`.
