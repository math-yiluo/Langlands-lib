# The inflated fundamental class and the unramified carry class

The module `Langlands.Endoscopy.Weighted.ArithmeticTorusCarry` compares two
classes in `H²(Gal(L/F), Lˣ)` for a nonarchimedean local field `F`:

- the inflation of a fundamental class of a finite Galois extension `E/F`;
- the inflation of the cyclic-algebra class of a uniformizer `π` from the
  unramified extension `U/F` of the same degree `n`.

Here `L` is a finite Galois extension containing both `E` and `U`, and every
field is embedded compatibly in `Ω = SeparableClosure F`.

## Statements

- `finiteInvariant_relativeInflation`: inflation from `E` to `L` preserves
  `finiteInvariant`. Both invariants are computed after inflating to the
  separable closure, so this is `relativeToContinuous_tower`.
- `finiteInvariant_cyclicClass`: the class `cyclicClass F U coord π` has finite
  invariant `ord(π)/n`. Here `coord` is the cyclic coordinate
  `finiteUnramifiedCyclicCoordinate`, which sends the arithmetic Frobenius to `1`.
  The proof combines `unitsModuleContinuousEquiv_symm_relativeToContinuous`,
  `invariant_unramified` and `spectralUnramifiedInvariant_cyclicClass`.
- `relativeInflation_cyclicClass` and `relativeInflation_H2π`: inflation applied
  to explicit cocycle representatives. Inflating the carry cocycle of `χ` gives
  the carry cocycle of `χ` composed with restriction.
- `exists_carry_correction`: suppose `a` is a `2`-cocycle of `Gal(E/F)` with
  `finiteInvariant = 1/n`, `π` has normalized order `1`, and `[U : F] = [E : F]`.
  Then there is a `1`-cochain `β` of `Gal(L/F)` such that, for all `h₁, h₂`,
  `inf a (h₁, h₂) - carry(χ h₁, χ h₂) • π = h₁ • β h₂ - β (h₁ h₂) + β h₁`, where
  `χ = coord ∘ res_U`. The two inflated classes both have invariant `1/n`, and
  `finiteInvariant_injective` says the invariant is injective over `L`.

This is the local class field theory input for the explicit description of the
local torus class at an arithmetic Frobenius. The comparison uses the positive
normalization of the invariant: an arithmetic Frobenius has carry coordinate `1`.
