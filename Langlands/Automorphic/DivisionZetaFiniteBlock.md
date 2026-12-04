# Finite-block factorization of division-algebra zeta integrals

Godement and Jacquet, *Zeta Functions of Simple Algebras*, LNM 260
(1972), proof of Corollary 13.8, formula (13.8.1), printed pp. 180–181,
factor the global zeta integral of a factorizable test and coefficient
into local zeta integrals. The comparison in the Lemma of Deligne,
Kazhdan and Vignéras, *Représentations des algèbres centrales simples
p-adiques* (1984), B.1.e, printed pp. 80–81, needs only the product over
a finite block of places times an integral over the complementary
group. This module proves that factorization for the global zeta
integral `zetaIntegral F A` of `DivisionGlobalZetaFunctionalEquationStatement`
with any prescribed local additive Haar measures on the block.

## Local measures

`finiteUnitChart F A p` is the place chart `G(F_p) ≃ (F_p ⊗_F A)ˣ` for
`G = FiniteAlgebraUnits.groupScheme (Module.finBasis F A)`.
`exists_placeZetaHaar` takes an additive Haar measure on `F_p ⊗_F A`. It
gives a Haar measure `ν` on `G(F_p)` such that, for every pair `φ, f` with
`f` vanishing off the units and every exponent `u`, the following hold
for `a(g) = φ(g) f(g) |Nrd(g)|^u`, with `g` read through the chart:

- `simpleZetaIntegrand` is integrable for the additive measure if and
  only if `a` is integrable for `ν`;
- `simpleZetaIntegral |·|_p n addMeasure φ f u = ∫ a dν`, with
  `n = reducedDegree F A` and `|·|_p` the normalized absolute value.

The measure is the image under the chart of the unit Haar measure of
`exists_simpleZetaUnitHaar`. `finiteReducedNormAbs_eq_normalizedAbs`
identifies the two reduced-norm absolute values.

## Statement

Let `S` be a finite set of finite places and let
`C = finiteFactorComplement F G (finitePlaceSelection F S)` be the
subgroup of adelic points with trivial components on `S`. Fix additive
Haar measures `addMeasure p` on `F_p ⊗_F A` for `p ∈ S`.
`DivisionZetaFiniteBlockStatement F A S addMeasure` asserts that there is
one Haar measure `newHaar` on `C` with the following property. Take a
function `Φ` on the adelic algebra, a function `f` on the adelic points,
local functions `φ p` and `c p` with `c p` zero off the units, and
functions `Φrest` and `frest` on `C`. Suppose that for every
`z ∈ ∏_{p ∈ S} G(F_p)` and `k ∈ C`

- `Φ(insertFiniteFactors z · k) = (∏_p φ_p(z_p)) · Φrest(k)`, and
- `f(insertFiniteFactors z · k) = (∏_p c_p(z_p)) · frest(k)`.

Then for every complex `u`, writing
`a = ∏_{p ∈ S} simpleZetaIntegral |·|_p n (addMeasure p) (φ p) (c p) u`
and `b(k) = Φrest(k) frest(k) |Nrd(k)|^u`:

- `zetaIntegral F A Φ f u = a · ∫_C b d(newHaar)`;
- if `a ≠ 0` and `zetaIntegrand F A Φ f u` is integrable for Haar measure
  on the adelic points, then `b` is integrable for `newHaar`.

## Proof

`divisionZetaFiniteBlock` proves the statement. `exists_placeZetaHaar`
gives local Haar measures `ν p`. `adelicFiniteBlockHaar` gives the
measure `newHaar` on `C`: the map `(z, k) ↦ insertFiniteFactors z · k`
carries the product of `Measure.pi ν` and `newHaar` to Haar measure on
the adelic points. `divisionZetaNormLocalization` splits the idelic
absolute value of the reduced norm into the local factors at `S` and the
factor at `k`. So the global integrand at `insertFiniteFactors z · k` is
the product of the local integrands and `b(k)`. Fubini's theorem for
the finite product of local integrals gives the identity. For the
integrability claim, integrability of the product function with a
nonzero first integral forces the second factor to be integrable.
