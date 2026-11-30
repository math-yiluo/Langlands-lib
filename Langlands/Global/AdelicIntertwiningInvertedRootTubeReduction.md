# Tested intertwining terms on the inverted-root tube

Module `Langlands.Global.AdelicIntertwiningInvertedRootTubeReduction`.

## Statement

`Langlands.Global.IntertwiningInvertedRootTubeReductionStatement` is the implication

`IntertwiningInvertedRootExpansionStatement → IntertwiningInvertedRootIntegrabilityStatement →
IntertwiningInvertedRootCuspidalTestContinuationStatement`,

and `Langlands.Global.intertwiningInvertedRootTubeReduction` proves it. The first premise
(module `AdelicIntertwiningInvertedRootExpansionStatement`, Bernstein–Lapid Theorem 2.3 (3), (6)
and §8.6) expands the operator `M(n, μ) φ'` on the `P_{I'}`-regular region in finitely many
automorphic forms `Φ i` along `P_J`, with coefficients meromorphic with poles along the
hyperplanes of the inverted roots. The second (module
`AdelicIntertwiningInvertedRootIntegrabilityStatement`, Bernstein–Lapid §2.2 after
Mœglin–Waldspurger II.1.6 (iv)) gives the absolute convergence of the intertwining integral on the
tube of parameters `R`-regular for the inverted roots. The conclusion (module `AdelicIntertwiningInvertedRootStatement`) asks for
coefficients with the same kind of poles whose domain contains the whole inverted-root tube and
for the agreement of the cuspidal tests of the intertwining integral with the expansion on the
tube.

## Auxiliary results

- `StandardParabolicFamily.finite_invertedRoots`: the inverted roots are finitely many, being
  restrictions of positive relative roots of the maximal split torus.
- `StandardParabolicFamily.invertedRootForm`, `setOf_isInvertedRootRegular_eq`,
  `isOpen_isInvertedRootRegular_inCoordinates`, `convex_isInvertedRootRegular_inCoordinates`: in
  every linear chart `e`, the inverted-root tube is the finite intersection of the open
  half-spaces `R < B(Re (e s)|_{A_J}, β)`, hence open and convex.
- `StandardParabolicFamily.isInvertedRootRegular_of_isRegularParameter`: a parameter regular
  for all roots of `A_J` in `U_J` is regular for the inverted ones.
- `differentiable_heightPower_comp_linearMap`: `s ↦ m_P(g)^{L s}` is entire.
- `differentiableOn_intertwiningOperator_of_integrable`: on an open set of chart parameters
  where the intertwining integral converges absolutely at `g`, the operator at `g` is
  holomorphic. The norm of the integrand is `|φ(y)| · |exp ⟨L s, H(y)⟩|`, convex in `s`
  (`convexOn_norm_mul_cexp_linear`), the integrand is continuous on the quotient
  (`continuous_intertwiningIntegrand`), so the integral is holomorphic on the interior of its
  convex set of convergence (`differentiableOn_integral_interior_of_convex_norm`), and the
  height power in front is entire.
- `isMeromorphicOn_piecewise_of_eqOn`: a function `v` meromorphic with domain `D` and a function
  `f` holomorphic on an open set `T`, equal to `v` on `T ∩ D`, glue (`f` on `T`, `v` elsewhere)
  to a function meromorphic with domain `D ∪ T`. Holomorphy on `D ∪ T` is local; the local
  denominators of `v` serve, the identity `g · (glued) = h` extending from the dense subset
  `(D ∪ T) ∩ W ∩ D` by continuity.
- `eqOn_of_meromorphic_of_isPreconnected_inCoordinates`: a function holomorphic on a
  preconnected open set `W` and equal on a nonempty open subset to a function meromorphic with
  domain `D` equals it on `W ∩ D` (`eq_of_hasLocalDenominators`).

## Tested expansion on an open convex convergence region

`exists_invertedRootCuspidalTestExpansion_on` takes a region \(T\) that is open and convex in
every linear chart, lies in the domain of absolute convergence for every \(g\), and contains
the source-regular region for some threshold \(R_1\). It gives meromorphic coefficients with
inverted-root poles on a domain containing \(T\) and the tested expansion on \(T\).

1. The inverted-root expansion gives `Φ₀ i` automorphic along `P_J`, coefficients `coeff₀ i` meromorphic
   with inverted-root poles on `D`, and `R₀` with `M(n, μ) φ' = ∑ coeff₀ i μ · Φ₀ i` on the
   `R₀`-regular region. A chart `e : ℂ^m ≃ X^*(P_{I'}) ⊗ ℂ` exists
   (`exists_complexParameterEquiv`).
2. A linearly independent subfamily `Φ t = Φ₀ (σ t)` spans the `Φ₀ i`
   (`exists_fin_linearIndependent_subfamily`); the expansion is rewritten in it with the
   coefficients `coeff t = ∑ j, coeff₀ j · A j t` (`sum_mul_eq_sum_of_expansion`), which are
   meromorphic on `D` (`isMeromorphicInCoordinatesOn_sum'`) with inverted-root poles
   (`HasRootHyperplanePoles.sum_mul`).
3. By linear independence each coefficient is read off at finitely many points:
   `c t = ∑ j, (∑ t', c t' · Φ t' (q t j)) · b t j` (`exists_points_coeff_eq`). Put
   `ct t μ = ∑ j, M(n, μ) φ' (q t j) · b t j`; on the regular region `coeff t = ct t`.
4. In every chart the operator at every `g`, hence every `ct t`, is holomorphic on `T`
   by `differentiableOn_intertwiningOperator_of_integrable`. The regular region `O` for
   the bound `max R₀ R₁` is open, nonempty (`nonempty_regularParameter_inCoordinates`)
   and contained in `T`.
5. The identity theorem `eqOn_of_isPreconnected_of_eventuallyEq` gives
   `M(n, μ) φ' (g) = ∑ t, ct t μ · Φ t g` for every `μ` in `T` and every `g`, since both
   sides are holomorphic there and agree on `O`. Likewise `ct t = coeff t` on `T ∩ D`
   (`eqOn_of_meromorphic_of_isPreconnected_inCoordinates`).
6. The new coefficient is `ct t` on `T` and `coeff t` elsewhere, with domain `D ∪ T`. In every
   chart it is the piecewise function of step 5, so it is meromorphic
   (`isMeromorphicOn_piecewise_of_eqOn`); it equals `coeff t` on the dense set `D`, so it has
   inverted-root poles on `D ∪ T`
   (`HasRootHyperplanePoles.of_eqOn_of_isMeromorphicInCoordinatesOn`).
7. For `μ` in `T`, the intertwining integral is `m_{P_J}^{nμ}` times the operator, so by
   step 5 it is the twist `[∑ t, ct t μ · Φ t]_{nμ}`. The constant term along `P_J` fixes the
   intertwining integral (`constantTerm_intertwiningIntegral`) and the automorphic `Φ t`
   (`constantTerm_eq_self_of_automorphicOn`); the twist leaves the norm-one Levi pairing as the
   factor `m_{P_J}(g)^{nμ}` (`leviPairing_parameterTwist`,
   `leviPairing_constantTerm_parameterTwist`); and the pairing with a cusp form `ψ` is linear
   on the `Φ t`, which lie in its pairing domain because cusp forms have integrable weighted
   majorants (`leviCuspFormPairingMajorant`,
   `mem_leviPairingDomain_of_isAutomorphicOn_of_majorant`, `leviPairing_finsetSum`). This gives
   the tested identity with the coefficients `ct t μ`, which are the new coefficients on `T`.

## Proof of `intertwiningInvertedRootTubeReduction`

The second premise gives absolute convergence on the `R₁`-regular tube of the inverted roots.
This tube is open and convex in coordinates and contains the `R₁`-regular source region.
Applying `exists_invertedRootCuspidalTestExpansion_on` to the tube gives the tested expansion
there with bound `R₁`.

## Sources

Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer. Math. Soc. 37
(2024), §2.2, Theorem 2.3 (3), (6) and §8.6; Mœglin–Waldspurger, *Spectral decomposition and
Eisenstein series* (1995), II.1.6 (iv) and I.2.18 (rapid decay of cusp forms). The passage from
the regular region to the inverted-root tube by holomorphy on the convex tube and the identity
theorem follows the route of these sources; the gluing of coefficients is a general fact about
meromorphic functions proved here.
