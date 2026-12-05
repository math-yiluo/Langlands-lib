# Principal-series parameters from Hecke characters

The module `Langlands.Shimura.Unitary.KottwitzSphericalParameterReduction` proves
`sphericalParameterExistence_of`: the existence of principal-series parameters for spherical
representations of the chart groups follows from two propositions about the chart level.

## Statement

`sphericalParameterExistence_of σ n h0 h1 : SphericalParameterExistenceStatement.{u, v, w, uL, uV, uΩ} σ n`
for

- `h0 : ChartLevelCompactOpenStatement.{u, v, w} σ n` (module
  `KottwitzChartLevelCompactOpenStatement`): for `0 < n`, the level `c.level` of every
  unramified chart `c` at every finite place `p` is open and compact in `G(ℚ_p)`;
- `h1 : SphericalHeckeCharacterRealizationStatement.{u, v, w, uΩ} σ n` (module
  `KottwitzSatakeCharacterStatement`): for `0 < n` and `p` unramified in `K`, every
  `Ω`-algebra homomorphism `ω` from the Hecke algebra `LevelHeckeAlgebra Ω c.level` to an
  algebraically closed field `Ω` of characteristic zero is the eigencharacter of a nonzero
  `c.level`-fixed vector of the unnormalized principal series `c.principalSeries ξ` of an
  unramified character `ξ`.

The conclusion `SphericalParameterExistenceStatement σ n` (module
`KottwitzSphericalParameterStatement`) says: for `0 < n`, every admissible smooth
representation `π` of `G(ℚ_p)` over a field `L` with `c.IsSphericalIrreducible Ω π` has a
character `ξ : c.torus →* Ωˣ` with `c.HasPrincipalSeriesParameter π ξ`, that is, `ξ` is
unramified and `Ω ⊗_L π` is a subquotient of `c.principalSeries ξ`. The universe of `Ω` is the
same in `h1` and in the conclusion.

## Proof

Let `0 < n`, `p`, `c`, `L`, `Ω` and `π` be given, with `π` admissible and
`c.IsSphericalIrreducible Ω π`: `p` is unramified in `K`, `Ω ⊗_L π` is irreducible, and `π`
has a nonzero `c.level`-fixed vector.

1. *The level.* By `h0`, `c.level` is open and compact; let `J : CompactOpenLevel` be it.
2. *The spherical space of `Ω ⊗_L π`.* Let `ρ = Cohomology.baseChangeRepresentation Ω π`, the
   representation `g ↦ 1 ⊗ π(g)` on `Ω ⊗_L V`, which is the Library's `scalarExtension Ω π`
   by definition. It is smooth (`Cohomology.isSmooth_baseChangeRepresentation`). Its
   `c.level`-fixed vectors are `Ω ⊗_L π^{c.level}` (`fixedVectorsBaseChangeEquiv`), which is
   finite-dimensional over `Ω` because `π` is admissible, and nonzero because
   `π^{c.level} ≠ 0`.
3. *A Hecke eigenvector.* The Hecke algebra `LevelHeckeAlgebra Ω c.level` acts on these fixed
   vectors and is commutative (`unramifiedChartHeckeCommutative`, since `p` is unramified in
   `K`). By `LinearAlgebra.exists_algHom_eigenvector` (module
   `Langlands.LinearAlgebra.CommutativeAlgebraEigenvector`) there are an `Ω`-algebra
   homomorphism `ω` and a nonzero fixed vector `v₀` with `a • v₀ = ω(a) v₀` for every `a`.
4. *A principal series with the same character.* By `h1` there are an unramified `ξ` and a
   nonzero `c.level`-fixed vector `f` of `c.principalSeries ξ` with `a • f = ω(a) f`.
5. *Equal averages.* Put `c(g) = |J/(J ∩ g J g⁻¹)|⁻¹ ω(doubleCoset J g)`. By
   `averageMap_apply_eq_doubleCoset_smul` (module `Langlands.Shimura.LevelHeckeAverage`), the
   `J`-average of `ρ(g) v₀` is `c(g) v₀` and the `J`-average of the translate of `f` by `g` is
   `c(g) f`.
6. *The subquotient.* `exists_subquotient_of_average_eigen` (module
   `Langlands.Representation.Compact.AverageEigenSubquotient`), applied to the principal series,
   to `ρ`, which is irreducible, and to `f`, `v₀`, `c`, gives a subrepresentation of
   `c.principalSeries ξ` with an intertwining map onto `Ω ⊗_L π`. This is
   `IsSubquotientOf (c.principalSeries ξ).representation (scalarExtension Ω π.representation)`,
   and with the hypotheses on `π` and the unramifiedness of `ξ` it is
   `c.HasPrincipalSeriesParameter π ξ`.

## Origin

The route is Cartier's (*Representations of p-adic groups: a survey*, Corvallis Part I (1979),
§4.4, Theorem 4.3 and property (d) of the spherical principal series, printed pp. 151–152,
source `cartier-1979-representations-padic-groups`). Cartier shows that the `K`-fixed vectors
of a spherical representation form a line on which the Hecke algebra acts by a character `ω`,
that `ω = ω_χ` for an unramified `χ` (Corollary 4.2), that the representation is determined by
its spherical function, and that the spherical constituent of `I(χ)` has spherical function
`Γ_χ`. The proof above avoids spherical functions and Jordan–Hölder constituents. It needs only
a common Hecke eigenvector (not a one-dimensional fixed space), and compares the
level-averages of translates directly, which are determined by `ω`.
