# Coefficients of unitary representations of a local division algebra and averaging

Module `Langlands.Automorphic.DivisionMemberGammaAverage`, namespace
`Langlands.Automorphic.DivisionHeckeClass`.

Let `D` be a central division algebra over a nonarchimedean local field `K`, with the module
topology, `μ` an additive Haar measure on `D`, and `π` a representation of `Dˣ` on a complex inner
product space `H` (`Representation ℂ Dˣ H`), unitary in the sense
`⟪π g v, π g w⟫ = ⟪v, w⟫` where this is assumed. The lattices, shells and congruence subgroups are
those of `Langlands.Algebra.LocalDivisionLattices`.

## Coefficients

`unitCoefficient π y z` is the function `x ↦ ⟪y, π(x) z⟫` on the units of `D`, extended by `0`
(`unitCoefficient_units`, `unitCoefficient_zero`, `unitCoefficient_inverse_units`). If
`π u z = z`, the coefficient is invariant under right multiplication by `u`
(`unitCoefficient_mul_right`), and if `π u⁻¹ z = z` the contragredient coefficient
`x ↦ ⟪y, π(x⁻¹) z⟫` is invariant under left multiplication by `u`
(`unitCoefficient_inverse_mul_left`). For unitary `π`, right multiplication by `u` in the
contragredient coefficient of `z` moves `π u` onto the first vector:
`⟪z, π((x u)⁻¹) z⟫ = ⟪π u z, π(x⁻¹) z⟫` (`unitCoefficient_inverse_mul_right`).

When `z` is fixed by `unitLattice K D k`, both coefficients are invariant under translation by
`lattice K D (k + 1 + ordD x)` near `x ≠ 0` (`unitCoefficient_add`,
`unitCoefficient_inverse_add`): `x + t = x (1 + x⁻¹ t) = (1 + t x⁻¹) x`.

## Integrability

`shellWeight_mem_schwartzBruhat`: if `Φ` is a Schwartz–Bruhat function vanishing on a lattice and
`f` is invariant under translation by `lattice K D (k + 1 + ordD x)` near every `x ≠ 0`, then
`shellWeight q Φ f` is locally constant with compact support. Near points of the lattice where `Φ`
vanishes it is `0`; near `x ≠ 0` the factors `Φ`, `f` and `ordD` are constant on a neighbourhood
(`ordD_add_of_mem`). `integrable_of_mem_schwartzBruhat` then gives integrability.

## Right multiplication

* `mulRightCLE K u`: right multiplication by a unit as a continuous `K`-linear equivalence.
* `map_mul_right_eq_self`: if `ordD u = 0`, right multiplication by `u` preserves `μ`. The image of
  `μ` is an additive Haar measure, hence a multiple of `μ` (`Measure.isAddLeftInvariant_eq_smul`;
  `D` is locally compact and second countable as a finite-dimensional space over `K`), and the two
  measures agree on the compact open set `lattice K D 0`, which right multiplication by `u` maps
  onto itself (`mul_mem_lattice_iff`).
* `setIntegral_shell_mul_right`: integrals over a shell are unchanged by right multiplication by
  such a `u` (`mul_mem_shell_iff`).

## Averaging

* `finite_quotient_unitLattice`: for `ℓ ≤ k`, `unitLattice K D k` has finitely many cosets in
  `unitLattice K D ℓ`. The map `u ↦ u - 1` sends the cosets injectively into the quotient of the
  compact group `lattice K D (ℓ + 1)` by its open subgroup `lattice K D (k + 1)`, which is finite.
* `exists_average`: if `z` is fixed by `unitLattice K D k` and `ℓ ≤ k`, the sum `w` of the vectors
  `π(c) z` over representatives `c` of these `N > 0` cosets is fixed by `unitLattice K D ℓ`, lies
  in every `π`-invariant subspace containing `z`, and satisfies `Λ w = N Λ z` for every additive
  `Λ` with `Λ (π u z) = Λ z` for `u ∈ unitLattice K D ℓ`.
* `setIntegral_shell_eq_zero`: for unitary `π`, let `z ∈ T` be fixed by `unitLattice K D k`, `T` a `π`-invariant
  subspace without nonzero vectors fixed by `unitLattice K D ℓ`, `ℓ ≤ k`, and `Ψ` a
  Schwartz–Bruhat function vanishing on a lattice with `Ψ(y u) = Ψ(y)` for `y` in a shell `m` and
  `u ∈ unitLattice K D ℓ`. Then `∫_{shell m} Ψ(y) ⟪z, π(y⁻¹) z⟫ dμ(y) = 0`. The functional
  `Λ v = ∫_{shell m} Ψ(y) ⟪v, π(y⁻¹) z⟫ dμ(y)` is additive and, by the substitution `y ↦ y u`,
  satisfies `Λ(π u z) = Λ z`; so `N Λ z = Λ w = Λ 0 = 0`.

## Sources

The averaging argument is the classical computation of Gauss sums on a congruence subgroup; the
proofs are internal.
