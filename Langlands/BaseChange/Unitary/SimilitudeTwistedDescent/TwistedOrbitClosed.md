# Closed twisted orbits of unitary similitudes with regular norm

Let `D` be an unramified similitude datum over a characteristic-zero nonarchimedean local field
`F`, with multiplier algebra `L`, cyclic action `θ = D.action` of order `d = D.degree` on the
upper similitude group `G_L = D.upper.G`, and norm `N(δ) = δ θ(δ) ⋯ θ^{d-1}(δ)` (`D.norm`). This
module proves that the twisted orbit `{g⁻¹ δ θ(g)}` of an element `δ` whose norm is regular
semisimple is closed in `G_L`, and deduces the integrability of twisted orbital integrals. In
the descent of twisted orbital integrals to a standard Levi (Labesse, Astérisque 257 (1999),
pp. 90–91), this is the convergence of the twisted orbital integral at a norm of a regular
semisimple element.

## Twisted conjugation by elements near one

- `eventually_exists_twistedConj_mem`: in a σ-compact, locally compact Hausdorff topological
  group `G` with an automorphism `θ ∈ G ≃ₜ* G`, if the twisted orbit of `r` is locally closed,
  then for every neighborhood `U` of one, every point of the orbit near `r` is
  `twistedConj θ k r` for some `k ∈ U`. The orbit map identifies the quotient by the twisted
  centralizer with the orbit (`twistedOrbitHomeomorph`), and the quotient map is open
  (`leftQuotient_isOpenQuotientMap`), so the image of an open `U` is relatively open in the
  orbit.

## Restriction to a centralizer and scalars

- `centralizerAut`: an automorphism `ρ` of a group fixing `g` restricts to an automorphism of
  the centralizer of `g`; `centralizerAut_pow_val` computes its powers.
- `SimilitudeModel.continuous_ringScalarMatrix`, `SimilitudeModel.continuous_scalarUnits`: for a
  similitude model over a commutative topological ring `S`, scalar matrices and scalar units
  depend continuously on the scalar.

## The twisted orbit is closed

Write `C = D.upper`, `Z = C.matrixUnit z` for the matrix of `z ∈ G_L`, `θ_H = D.ambientAction`
for the action on the ambient units, and `Y` for the matrix of `N(z)`.

- `continuous_norm`: the norm is continuous (`continuous_orderedNorm`, with
  `continuous_action` of `Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.TwistedCentralizer`).
- `norm_twistedConj`: `N(x⁻¹ δ θ(x)) = x⁻¹ N(δ) x`, from `orderedNorm_twistedConj` and
  `θ^d = 1`.
- `eventually_exists_twistedConj_of_norm_eq`: let `N(z)` be regular semisimple. For `t` near one
  in `G_L` with `N(t z) = N(z)`, there is `s` with `t z = s⁻¹ z θ(s)`.

  Proof. Let `ρ = Ad(Z) ∘ θ_H`. It fixes `Y`, and `ρ^d = Ad(Y)`
  (`conj_mul_apply_orderedNorm`, `conj_mul_pow_of_period`). Let `A` be the commutant of `Y` in
  the ambient units. It is commutative because `Y` is regular semisimple
  (`unitCommutantCommGroup`), and `ρ` restricts to an automorphism of `A` with `ρ^d = 1`. The
  matrix `T` of `t` has norm one for `ρ` and commutes with `Y`
  (`orderedNorm_conj_mul_eq_one`, `commute_orderedNorm_of_mul_eq`), so `T ∈ A`. As `t` is a
  similitude, `T · T* = μ` is the scalar matrix of the multiplier `μ` of `t`. Apply
  `eventually_exists_root_of_orderedNorm_eq_one` to `A` and `Lˣ` (`unitCommutant_powRootData`,
  `UnramifiedEtaleCoordinates.powRootData_units`), with `c(a) = a a*` (the adjoint preserves
  `A`: `commutantAdjoint`) and `j` the scalar units. For `t` near one this gives `u ∈ A` with
  `u^d = T`, `N^ρ_d(u) = 1` and `u u* = λ` scalar for some `λ ∈ Lˣ`. So `u` is the matrix of
  a similitude. All `ρ^k(u)` are matrices of similitudes, since `ρ` maps the matrix of `g` to
  that of `z θ(g) z⁻¹`. Hence so is the cochain `S = ∏_{k<d} ρ^k(u)^k`, say of `s`. By
  `inv_mul_apply_hilbertCochain`, `S⁻¹ ρ(S) = u^d = T`, that is `T Z = S⁻¹ Z θ_H(S)`.
  Injectivity of the matrix map (`matrixUnit_injective`) gives `t z = s⁻¹ z θ(s)`.
- `isRegularSemisimple_norm`: if `γ` in a base standard Levi is regular semisimple and
  `D.IsLeviNormOf P γ δ`, then `N(δ)` is regular semisimple: its matrix is conjugate to that
  of the base change of `γ` (`regular_baseChange`, `isRegularSemisimple_conj`).
- `norm_twistedConj_mem_conjugacyClass`: the norm of a twisted conjugate of `δ` lies in the
  conjugacy class of `N(δ)`.
- `eventually_mem_twistedOrbit`: let `N(z)` be regular semisimple. Every `x` near `z` whose norm
  is conjugate to `N(z)` lies in the twisted orbit of `z`. The conjugacy class of `N(z)` is
  closed (`isClosed_conjugacyClass` of
  `Langlands.BaseChange.Unitary.SimilitudeRegularOrbitClosed`). By
  `eventually_exists_twistedConj_mem`, `N(x) = k⁻¹ N(z) k` with `k` near one. Then
  `x' = k x θ(k)⁻¹` is near `z` with `N(x') = N(z)`, and
  `eventually_exists_twistedConj_of_norm_eq`, applied to `t = x' z⁻¹`, gives
  `x' = s⁻¹ z θ(s)`, so `x = (s k)⁻¹ z θ(s k)`.
- `isClosed_twistedOrbit`: **if `N(δ)` is regular semisimple, the twisted orbit of `δ` (for
  the homeomorphism `actionHomeomorph`) is closed.** The orbit lies in the closed set `Φ` of
  elements whose norm is conjugate to `N(δ)`. A point `z` of its closure lies in `Φ`, so `N(z)`
  is regular semisimple. By `eventually_mem_twistedOrbit`, points of the orbit of `δ` near `z`
  lie in the orbit of `z`, so the two orbits meet and `z` lies in the orbit of `δ`.
- `integrable_twistedOrbitFunction`: if `N(δ)` is regular semisimple, the twisted orbit function
  of a continuous compactly supported function is integrable for every measure on the quotient
  by the twisted centralizer that is finite on compact sets
  (`twistedOrbitFunction_integrable_of_isClosed`; `G_L` is second countable and locally
  compact).
