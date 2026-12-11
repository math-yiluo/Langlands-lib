# Ordered norms, a Hilbert 90 cochain and `d`-th roots near one

This module collects the algebraic and topological tools used to show that twisted orbits under
a cyclic action of order `d` are closed (the module
`Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.TwistedOrbitClosed`). Here
`orderedNorm σ d x = x · σ(x) ⋯ σ^{d-1}(x)` is the ordered norm of the Library module
`Langlands.BaseChange.Unitary.UnramifiedSimilitude`.

## Ordered norms

For an automorphism `σ` of a group `A`:

- `orderedNorm_one`: the ordered norm of `1` is `1`.
- `orderedNorm_succ'`: `N_{d+1}(x) = x · σ(N_d(x))`, the ordered norm unfolded from the left.
- `conj_mul_pow`: `(Ad(z) ∘ σ)^k = Ad(N_k(z)) ∘ σ^k`, by induction with `orderedNorm_succ'`.
- `orderedNorm_mul`: `N_k(t z) = N^{Ad(z) ∘ σ}_k(t) · N_k(z)`: the ordered norm of a product
  `t z` splits into the ordered norm of `t` for the twisted automorphism `Ad(z) ∘ σ` and that of
  `z`. Induction on `k`, using `conj_mul_pow`.
- `continuous_mulAut_pow`, `continuous_orderedNorm`: in a topological group, the powers of a
  continuous automorphism and its ordered norms are continuous.

## A Hilbert 90 cochain

For an automorphism `σ` of a commutative group `A`:

- `orderedNorm_eq_prod`: `N_d(x) = ∏_{k<d} σ^k(x)`; hence `orderedNorm_pow`:
  `N_d(x^m) = N_d(x)^m`.
- `hilbertCochain σ d u = ∏_{k<d} σ^k(u)^k`.
- `inv_mul_apply_hilbertCochain`: if `σ^d(u) = u` and `N_d(u) = 1`, the cochain `s` satisfies
  `s⁻¹ σ(s) = u^d`. In additive notation, with `a_k = σ^k(u)`:
  `σ(s) + Σ_{k<d} a_{k+1} = Σ_{k<d} (k+1) a_{k+1} = s + d · a_d`, and
  `Σ_{k<d} a_{k+1} = N_d(u) - a_0 + a_d = 0` since `a_d = a_0 = u`.

This is the standard computation showing that the Tate cohomology group `Ĥ⁻¹` of a cyclic
group of order `d` is killed by `d`. Here it is used near the identity, after taking a `d`-th
root of norm one.

## Twisted norms of a fixed period

For an automorphism `θ` of a group `H` with `θ^d = 1` and `Z ∈ H`:

- `conj_mul_apply_orderedNorm`: `Ad(Z) ∘ θ` fixes `N_d(Z)`, by `apply_orderedNorm`.
- `conj_mul_pow_of_period`: `(Ad(Z) ∘ θ)^d = Ad(N_d(Z))`.
- `orderedNorm_conj_mul_eq_one` (no period needed): if `N_d(T Z) = N_d(Z)`, then `T` has ordered
  norm one for `Ad(Z) ∘ θ` (by `orderedNorm_mul`).
- `commute_orderedNorm_of_mul_eq`: under the same equation, `T` commutes with `N_d(Z)`. Writing
  `ρ = Ad(Z) ∘ θ`, `apply_orderedNorm` gives `ρ(N^ρ_d(T)) = T⁻¹ N^ρ_d(T) ρ^d(T)`; with
  `N^ρ_d(T) = 1` and `ρ^d = Ad(N_d(Z))` this is `T = N_d(Z) T N_d(Z)⁻¹`.

## `d`-th roots near one

`PowRootData d A`, for a commutative topological group `A`, says that `A` has finitely many
`d`-th roots of one and that `a ↦ a^d` is an open map.

- `PowRootData.of_equiv`, `PowRootData.pi`: transport along isomorphisms of topological groups,
  and finite products.
- `PowRootData.eventually_eq_one`: in a `T₁` group, near one the only `d`-th root of one is `1`
  (the finitely many other roots form a closed set missing `1`).
- `PowRootData.image_mem_nhds`: the `d`-th powers of a neighborhood of one form a neighborhood
  of one.
- `eventually_exists_root_of_orderedNorm_eq_one`: let `A`, `B` be commutative topological groups
  with `PowRootData d`, `A` a `T₁` topological group, `ρ` a continuous automorphism of `A`,
  `c : A → A` continuous with `c 1 = 1` and `c(x^d) = c(x)^d`, and `j : B →* A` continuous. For
  `(τ, μ)` near `(1, 1)` with `N^ρ_d(τ) = 1` and `c(τ) = j(μ)`, there are `u ∈ A` and `l ∈ B`
  with `u^d = τ`, `N^ρ_d(u) = 1` and `c(u) = j(l)`. Proof: take `d`-th roots `u` of `τ` and
  `l` of `μ` in small neighborhoods of one. Then `N^ρ_d(u)` and `c(u) j(l)⁻¹` are `d`-th roots of
  one (by `orderedNorm_pow` and the hypotheses on `c`, `j`) lying near one, hence equal to one.
- `powRootData_field`: for `d ≠ 0` and a characteristic-zero nonarchimedean local field `K`,
  `PowRootData d Kˣ`. The roots of one form the finite group `rootsOfUnity d K`. The image of
  the `d`-th power map is open (`isOpen_range_powMonoidHom`), and the map onto its image is
  open by the open mapping theorem for σ-compact groups (`MonoidHom.isOpenMap_of_sigmaCompact`).
- `powRootData_finiteAlgebra`: the same for the units of a finite reduced commutative algebra
  over such a field with its module topology, a finite product of finite extensions
  (`IsArtinianRing.equivPi`).
- `UnramifiedEtaleCoordinates.powRootData_units`: the same for the units of the multiplier
  algebra `L = ∏_i B_i` of unramified étale coordinates.
- `UnramifiedUnitaryDatum.unitCommutant_powRootData`: the same for the commutant of a regular
  semisimple unit `g` of the ambient unit group, with its commutative group structure
  `unitCommutantCommGroup`. In each component the commutant is the unit group of
  `B_w[X]/(charpoly)`, a finite reduced algebra, embedded by evaluation at the component of `g`
  (`regularMatrixCentralizerAlgebra`). The argument is the one used for square roots in the
  module `Langlands.BaseChange.Unitary.SimilitudeRegularOrbitClosed`.
