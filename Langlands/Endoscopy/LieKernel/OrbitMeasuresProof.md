# Coherent orbital measures with self-dual Cartan normalization (proof)

The module `Langlands.Endoscopy.LieKernel.OrbitMeasuresProof` proves
`Langlands.Endoscopy.LieKernel.OrbitMeasuresStatement` (module
`Langlands.Endoscopy.LieKernel.OrbitMeasures`) as the theorem
`Langlands.Endoscopy.LieKernel.orbitMeasures`, in the statement's universe `u`.

## Statement

Let `F` be a nonarchimedean local field of characteristic zero, `G` a connected
reductive group over `F`, `ψ` a unitary additive character of `F` and `B` a `Pairing G`:
a symmetric, nondegenerate bilinear form on the Lie algebra `Space G` that is invariant
under the adjoint action of `G(F)`. For a regular `x`, `Cartan G x` is the kernel of
`ad x` and `torus G x` the stabilizer of `x` in `G(F)`. The statement asserts:

1. the restriction of `B` to `Cartan G x` is nondegenerate for every regular `x`;
2. for every Haar measure `dg` on `G(F)` there is a system `m : Measures G dg` (for each
   regular `x`, a Haar measure `dt_x` on `torus G x`, right-invariant, with a quotient
   measure on `torus G x \ G(F)` compatible with `dg` and `dt_x`) such that
   - the system is coherent (`CoherentMeasures`): whenever conjugation by `g` carries
     `torus G x` onto `torus G y`, it carries `dt_x` to `dt_y`, as measures on `G(F)`;
   - for each regular `x`, the self-dual measure `dV_x` of the bicharacter
     `(v, w) ↦ ψ(B(v, w))` on `Cartan G x` is an additive Haar measure and
     `CartanExponential G x dV_x dt_x` holds.

The mathematics is described in [OrbitMeasures](OrbitMeasures.md).

## Proof

The helper lemmas defined here are in the namespace `Langlands.Endoscopy.LieKernel.OrbitMeasuresProof`.
The route avoids logarithms and charts: derivatives are computed along one-parameter
families of Lie exponentials, using the exponential neighbourhood that
`Langlands.Endoscopy.LieKernel.cartanExponentialExists` provides.

### Derivatives of exponentials

1. `tendsto_slope`. Over a nontrivially normed ultrametric field `K`, let `a` be a
   bounded sequence and suppose `f s = ∑ s^k a_k` for `s` near `0`. Then
   `s⁻¹ (f s − a_0) → a_1` as `s → 0`, `s ≠ 0`. The tail `∑_{k≥2} s^k a_k` has norm at
   most `C ‖s‖²` by the ultrametric inequality for sums
   (`IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg`), so the error is at most
   `C ‖s‖`.
2. `matrix_slope`. Let `ρ` be a matrix representation of `G` and `h : F → G(F)` with
   `h 1` a Lie exponential of `V` and `h s` a Lie exponential of `s • V` for `s` near
   `0`. The matrix of `h s` in `ρ` is the sum of the exponential series of
   `s · dρ(V)`, so entrywise step 1 applies (the local field is normed by
   `LocalGalois.localNormedField`): `s⁻¹ (ρ(h s) − 1) → dρ(V)`. The coefficients
   `a_k = (dρ(V)^k)_{ij} / k!` are bounded because their series converges at `s = 1`.
3. `coord_smul`. In the coordinates `Lie.coordinateEquiv` of the Lie algebra, the
   rational adjoint action `g • y` is multiplication by the matrix of `g` in the
   coordinate adjoint representation `Lie.adjointRepresentation`
   (`Lie.adjointRepresentation_affineAction`, `rationalMatrix_eq_affineMatrix`).
4. `adjoint_slope`. With `h` as in step 2, `s⁻¹ (h s • y − y) → ⁅V, y⁆` for every `y`:
   apply step 2 to the adjoint representation, step 3, and
   `Lie.adjointKernelDifferential_mulVec` (the differential of the adjoint
   representation is `ad`).

### Skewness and nondegeneracy

5. `form_slope`. Let `b` be a bilinear form on a finite-dimensional space with its
   module topology, invariant under maps `g s`, and suppose
   `T_s y = s⁻¹ (g s y − y) → L y` as `s → 0`, `s ≠ 0`. Expanding
   `b (g s v) (g s w) = b v w` gives
   `b (T_s v) w + b v (T_s w) + s · b (T_s v) (T_s w) = 0` for `s ≠ 0`; the bilinear
   form is jointly continuous (`IsModuleTopology.continuous_bilinear_of_finite_left`),
   so in the limit `b (L v) w + b v (L w) = 0`.
6. `exp_nhds`, `exists_curve`. The theorem `cartanExponentialExists`, applied to an
   additive Haar measure, gives an open `U ∋ 0` in `Cartan G x` on which every vector
   has a unique Lie exponential in `torus G x`. For `V ∈ Cartan G x` choose `c ≠ 0`
   with `c • V ∈ U` since the punctured neighbourhoods of `0` in `F` are nontrivial
   ([`LinearHaarScaling.Internal.nhdsNE_neBot`](../../HarmonicAnalysis/LinearHaarScaling.md)).
   For `s` near `0` we have `s • (c • V) ∈ U`, giving a family `h : F → torus G x`
   as in step 2 for `c • V`.
7. `form_skew`. For regular `x` and all `v, w`, `B ⁅x, v⁆ w = −B v ⁅x, w⁆`: apply
   step 6 to `x ∈ Cartan G x`, then steps 4 and 5 to `B` and the maps `y ↦ h s • y`,
   and divide by `c`.
8. `cartan_disjoint_range`. Regularity says the discriminant `lieDiscriminant F x`, the
   determinant of the map induced by `ad x` on `Space G / Cartan G x`, is nonzero. So
   that map is injective, which means that `Cartan G x` meets the range of `ad x` only
   in `0`.
9. `restrict_nondegenerate` (part 1 of the statement). By step 8 and
   `Lie.range_sup_eq_top_of_ker_le`, the Lie algebra is the sum of the range of `ad x`
   and `Cartan G x`. If `v ∈ Cartan G x` is `B`-orthogonal to `Cartan G x`, it is also
   orthogonal to `⁅x, u⁆` for every `u`, by step 7 and `⁅x, v⁆ = 0`. So `v` is
   orthogonal to everything, and `v = 0` because `B` is nondegenerate. The other side
   follows by symmetry of `B`.

### The measures

10. `torus_comm`, `torus_right`. `torus G x` is the group of rational points of a torus
    (`RationalLie.stabilizerStatement`), hence commutative. So every left-invariant
    measure on it is right-invariant.
11. `selfDual_haar`. `Cartan G x` is a finite-dimensional space with its module
    topology. By step 9, `ψ(B(v, w))` is a self-dual bicharacter on it
    (`isSelfDualBicharacter_pairingCharacter`), and its self-dual measure `dV_x` is an
    additive Haar measure (`isAddHaarMeasure_selfDualMeasure`).
12. The system. For each regular `x`, the second part of `cartanExponentialExists`
    gives the unique Haar measure `dt_x` on `torus G x` with
    `CartanExponential G x dV_x dt_x`. It is right-invariant by step 10, `torus G x` is
    closed (`RationalLie.stabilizerStatement`), and `RationalLie.quotient_exists`
    supplies a quotient measure compatible with `dg` and `dt_x`. This defines
    `m : Measures G dg` and proves the last clause of the statement.

### Coherence

13. `cartan_le`. If `torus G x ≤ torus G a` for a regular `x`, then
    `Cartan G x ≤ Cartan G a`: for `V ∈ Cartan G x` take `h` from step 6; every `h s`
    fixes `a`, so by step 4 `⁅c • V, a⁆ = 0`, and `c ≠ 0`.
14. `sendsTorus_symm`, `smul_mem_cartan`, `cartanEquiv`, `torusEquiv`. Suppose
    conjugation by `g` carries `torus G x` onto `torus G y`. Then
    `torus G x ≤ torus G (g⁻¹ • y)`, so by step 13 every `V ∈ Cartan G x` commutes with
    `g⁻¹ • y`, and `g • V` commutes with `y`
    (`RationalLie.conjugation` preserves brackets). With the same argument for `g⁻¹`
    this gives the linear equivalence `cartanEquiv : Cartan G x ≃ Cartan G y`,
    `V ↦ g • V`, and the topological group isomorphism
    `torusEquiv : torus G x ≃ torus G y`, `t ↦ g t g⁻¹`.
15. `selfDual_map`. `B` is invariant under `g`, so `cartanEquiv` carries the pairing
    on `Cartan G x` to the pairing on `Cartan G y`: `B (g • v) (g • w) = B v w`. Hence
    it carries `dV_x` to `dV_y`
    (`UnitConjugation.map_selfDualMeasure_pairing_of_modulus_eq_one`, applied with the
    identity as the change of pairing in the second argument; its determinant `1` has
    Haar modulus `1`).
16. `cartanExponential_transport`. If `CartanExponential G x dV dt` holds, then so does
    `CartanExponential G y (φ_* dV) (κ_* dt)` for the maps of step 14: conjugation by
    `g` carries a Lie exponential `t` of `V` to a Lie exponential `g t g⁻¹` of `g • V`
    (`exponentialNaturality`), and Lie exponentials are unique
    (`CartanExponentialProof.lieExponential_unique`). The neighbourhood is the image of
    the one for `x`, and the mass identities transport along the two maps.
17. The main theorem. By steps 15 and 16, `CartanExponential G y dV_y (κ_* dt_x)` holds
    and `κ_* dt_x` is a Haar measure (`ContinuousMulEquiv.isHaarMeasure_map`). By the
    uniqueness in step 12, `κ_* dt_x = dt_y`. Pushing both forward to `G(F)` gives
    `CoherentMeasures`, since the inclusion of `torus G y` composed with `κ` is
    `t ↦ g t g⁻¹`.
