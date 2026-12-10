# Waldspurger's Theorem VIII.1.2 on actual rational points (proof)

Module: `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalDiscreteSeriesOrbitFinitenessProof`,
namespace `Langlands.HarishChandraSchwartz`.

## Result

`Langlands.HarishChandraSchwartz.rationalDiscreteSeriesOrbitFiniteness :
RationalDiscreteSeriesOrbitFinitenessStatement.{u, uV}`

The statement and its correspondence with Waldspurger 2003 are in
`RationalDiscreteSeriesOrbitFinitenessStatement.md`. It says: let `F` be a nonarchimedean local
field (of either characteristic), `G` an affine, locally finite type connected reductive group
scheme over `F` and `s : T → G` a split component with point image `A_G(F)`. Give `G(F)` the
canonical rational-point topology. For every Haar measure `mu` on `G(F) ⧸ A_G(F)` and every
compact open subgroup `H` of `G(F)`, the set `rationalDiscreteSeriesFixedOrbits G s mu _ H`
(Waldspurger's `Θ^H_G`) of orbits, under twisting by unitary unramified characters, of the
discrete-series classes of `G(F)` (in the carrier universe `uV`) having a nonzero `H`-fixed
vector is finite.

The theorem has the complete closed proposition as its type, with independent field universe
`u` and carrier universe `uV`. Positive characteristic, nonsplit and non-quasi-split groups are
included. By `isConnectedReductive_centralizerScheme` (module
`RationalDiscreteSeriesOrbitFinitenessStatement`) the Levi subgroups `Z_G(χ)` are connected
reductive, so the theorem applies to them, as Waldspurger uses VIII.1.2 for Levi subgroups.

## Proof

The Lean term is

```
rationalDiscreteSeriesOrbitFiniteness_of_compactIwasawaCuspidalInputs
  rationalIwasawaCompactExistence rationalCuspidalCentralProjectionFinite
  rationalCuspidalFixedCoefficientLifting
```

The reduction `rationalDiscreteSeriesOrbitFiniteness_of_compactIwasawaCuspidalInputs` (module
`RationalCuspidalCompactIwasawaFinitenessReduction`) has type

```
RationalIwasawaCompactExistenceStatement.{u} →
  RationalCuspidalCentralProjectionFiniteStatement.{u} →
  RationalCuspidalFixedCoefficientLiftingStatement.{u, uV} →
  RationalDiscreteSeriesOrbitFinitenessStatement.{u, uV}
```

and is applied to three closed theorems of the Library: `rationalIwasawaCompactExistence`
(module `RationalIwasawaCompactExistenceProof`, an Iwasawa decomposition `G(F) = P₀(F) K` with
`K` compact open), `rationalCuspidalCentralProjectionFinite` (module
`RationalCuspidalCentralProjectionFiniteProof`, Waldspurger's Proposition VIII.4.1) and
`rationalCuspidalFixedCoefficientLifting` (module `RationalCuspidalFixedCoefficientLiftingProof`,
the level form of the inclusion `A₂(G)_χ ⊂ p_χ(°C(G))` of Theorem VIII.4.2). The reduction
proceeds in two steps.

1. `rationalCuspidalCompactIwasawaFinitenessReduction` (same module) turns the three inputs into
   `RationalFixedCoefficientFinitenessStatement.{u, uV}`: for every continuous unitary character
   `χ` of `A_G(F)` trivial on `A_G(F) ∩ H`, the span of the `H`-bi-invariant coefficients of
   the discrete-series classes with central character `χ` and a nonzero `H`-fixed vector is
   finite dimensional.
2. `RationalFixedCoefficientFinitenessStatement.orbitFiniteness` (module
   `RationalFixedCoefficientFiniteness`) passes from step 1 to
   `RationalDiscreteSeriesOrbitFinitenessStatement.{u, uV}`. It applies step 1 at each allowed
   `χ`, rewrites the conclusion as a finite-dimensional container of the coefficients
   (`finiteDimensional_discreteSeriesCentralFixedCoefficientSpace_iff`) and invokes
   `finite_rationalDiscreteSeriesFixedOrbits_of_finiteDimensional` (module
   `RationalDiscreteSeriesOrbitFiniteness`). That theorem uses that the compact subgroup `H`
   lies in the common norm kernel `G¹`, that `A_G(F) ∩ G¹` is compact, and the linear
   independence of the coefficient spaces of inequivalent irreducible representations
   (`CoefficientIndependence`), the last step of Waldspurger's VIII.5.

## Dependencies

The imported modules `RationalCuspidalCompactIwasawaFinitenessReduction`,
`RationalIwasawaCompactExistenceProof`, `RationalCuspidalCentralProjectionFiniteProof` and
`RationalCuspidalFixedCoefficientLiftingProof` are in the Library, and through the first of them
`RationalFixedCoefficientFiniteness`.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après Harish-Chandra)*,
J. Inst. Math. Jussieu 2 (2003), 235–333, DOI 10.1017/S1474748003000082. The retained original
has literature ID `waldspurger-2003-plancherel` and SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`. Printed page numbers equal
PDF page numbers plus 234.

Théorème VIII.1.2 (printed p. 321): for every compact open subgroup `H` of `G`, the set
`Θ^H_G` is finite. Waldspurger proves it in VIII.5 (printed pp. 331–332) from Proposition
VIII.4.1 and Theorem VIII.4.2. The Lean proof follows that route: the finiteness of the
fixed-character coefficient span is item 1, and the passage from that span to twist orbits is
item 2.
