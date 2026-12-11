# Closed conjugacy classes of regular semisimple unitary similitudes

For a similitude model `C : SimilitudeModel S n` over a topological ring `S` that is
Hausdorff, with `n ≠ 0`, this module proves that the conjugacy class of a regular
semisimple element `γ` of the similitude group `C.G` is closed
(`SimilitudeModel.isClosed_conjugacyClass`). As a consequence, the orbital function of a
continuous compactly supported function at `γ` is integrable for every measure on the
quotient by the centralizer of `γ` that is finite on compact sets
(`SimilitudeModel.integrable_orbitFunction`). This is the integrability input of the
orbital integrals of regular semisimple elements used in the descent of orbital integrals
to Levi subgroups [Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque
257 (1999), pp. 90–91].

## Square roots in commutative unit groups

A private predicate records that a commutative topological group has finitely many square
roots of one and that squaring is an open map. It is stable under continuous isomorphisms
and finite products, holds for the unit group of a nonarchimedean local field of
characteristic zero, and therefore for the unit group of a finite product of such fields.
The private lemma `eventually_exists_fixed_sq` deduces: if a continuous automorphism `σ`
of such a group has `σ² = 1`, then every `σ`-fixed element near `1` is the square of a
`σ`-fixed element near `1`.

## The unit centralizer of a regular semisimple unit

In the namespace `UnramifiedUnitaryDatum`:

- `unitCommutant g`: the centralizer of `g` in the ambient unit group, with
  `mem_unitCommutant_iff`.
- `unitCommutantCommGroup`: the centralizer of a regular semisimple unit is commutative.
- Privately, the centralizer of a regular semisimple unit is identified, component by
  component, with the units of `AdjoinRoot` of the characteristic polynomial, a reduced
  finite algebra over the component field, hence a finite product of finite extensions;
  so it satisfies the square-root predicate above.
- `exists_tendsto_conjugator`: units with the characteristic polynomials of a regular
  semisimple unit `x` that converge to `x` are conjugates `a x a⁻¹` by units `a`
  converging to `1`. The conjugator is built from cyclic bases: a cyclic vector of `x`
  remains cyclic nearby, and the change of cyclic bases conjugates `x` to the nearby unit.

## Closedness of the conjugacy class

In the namespace `SimilitudeModel`:

- `continuous_adjointUnits`, `matrixUnit_mul_adjointUnits` (the similitude identity
  `g g* = ν(g)` as units), `adjoint_commute_matrixUnit` (the adjoint of a unit commuting
  with the matrix of a similitude commutes with it).
- `commutantAdjoint`, `continuous_commutantAdjoint`: the adjoint as a continuous
  automorphism of the commutative centralizer of the matrix of a regular similitude.
- `classFibre x`, `isClosed_classFibre`: the closed set of similitudes with the multiplier
  of `x` and the characteristic polynomials of `x` in every component.
- `frameGram_commute`: if `a y a⁻¹ = z` for similitudes `y`, `z` with the same multiplier,
  then the self-adjoint unit `a* a` commutes with the matrix of `y`.
- `eventually_conj_of_mem_classFibre`: elements of the fibre near a regular semisimple `y`
  are conjugates of `y` in `C.G`.
- `isClosed_conjugacyClass`: the conjugacy class of a regular semisimple `γ` is closed.
- `integrable_orbitFunction`: integrability of regular orbital functions, from the
  Library theorem `twistedOrbitFunction_integrable_of_isClosed`.

## Proof

The conjugacy class of `γ` lies in `classFibre γ`, which is closed. Let `z` be in the
closure of the class; then `z` lies in the fibre, is regular semisimple and has the same
fibre as `γ`. By `eventually_conj_of_mem_classFibre`, a neighbourhood of `z` in the fibre
consists of conjugates of `z`; this neighbourhood meets the class of `γ`, so `z` is
conjugate to `γ`.

For `eventually_conj_of_mem_classFibre`, `exists_tendsto_conjugator` gives, for fibre
elements `z` near `y`, units `a` near `1` with `a y a⁻¹ = z`. By `frameGram_commute`, the
self-adjoint unit `a* a` lies in the commutative centralizer of `y`, is fixed by the
adjoint `commutantAdjoint`, and tends to `1`. By `eventually_exists_fixed_sq` it is the
square `s²` of an adjoint-fixed unit `s` of the centralizer. Then `k = a s⁻¹` satisfies
`k* k = s⁻¹ a* a s⁻¹ = 1`, so `k` is a similitude of multiplier `1`, and `k y k⁻¹ = z`
because `s` commutes with `y`.
