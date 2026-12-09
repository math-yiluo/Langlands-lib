# The singular orbital identity on one factor of a split chart, for self-dual measures

The module states the singular orbital identity on one upper factor of a split unramified
chart. The base group factor is `GL_{r+1}(K_w)` and the extension group factor is
`GL_{r+1}(K_w ⊗[ℚ_p] L)` with its Frobenius. Centralizer measures are normalized by self-dual
measures of trace forms. `UpperFactorSingularIdentityStatement` is a proposition; this module
states it and does not prove it.

## Setting

Let `c` be an unramified chart of size `r + 1` at a prime `p` where every place of `E` splits in
`K` (`hsplit`), `D` a test datum with unramified extension `L` of `ℚ_p` of degree
`l = localDegree p θ nfun * j`, `w` an upper place with completion `K_w`
(`splitPlaceField w`), and `F` factor data (`SplitFactorData`, as in
`KottwitzSplitChartRegularIdentity`). The test functions are those of the regular case:
`b (Π_s factorTestFunction D hsplit F w s)` on `GL_{r+1}(K_w)`, for an unramified base change
homomorphism `b` of spherical Hecke algebras (`IsUnramifiedBaseChangeHom`), and
`upperFactorFunction D hsplit F w` on `GL_{r+1}(K_w ⊗ L)`. The ambient measures are
`sphericalHaar (splitPlaceField w) r` and `upperFactorHaar D F w`.

## Definitions

- `factorCommutant w y` is the commutant of `y ∈ GL_{r+1}(K_w)` in `M_{r+1}(K_w)`, as a
  `ℚ_p`-algebra. `factorMatrixTraceForm w` is `(X, Y) ↦ Tr_{K_w/ℚ_p}(tr(X Y))` and
  `factorCommutantTraceForm w y` its restriction to the commutant.
- `factorMatrixFrobenius D w` is the entrywise Frobenius on `M_{r+1}(K_w ⊗ L)`, and
  `factorTwistedCommutant D w z = {X | z Φ(X) = X z}` (`twistedCentralizerSubalgebra`, in
  `CentralExchangeTwisted`). `factorTensorTraceForm D w` is
  `(X, Y) ↦ Tr_{(K_w ⊗ L)/ℚ_p}(tr(X Y))`, and `factorTwistedCommutantTraceForm D w z` is its
  restriction to the twisted commutant, multiplied by `l⁻¹`.
- `factorCentralizerUnitsEquiv w y : glCentralizer y ≃* (factorCommutant w y)ˣ` (from
  `Langlands.CentralSimple.elementCentralizerUnits`) and
  `factorTwistedCentralizerUnitsEquiv D w z : sigmaCentralizer (factorFrobeniusOver D w) (r + 1) z ≃* (factorTwistedCommutant D w z)ˣ`
  (from `twistedCentralizerUnitsEquiv`; `entrywiseAut_factorFrobeniusOver` identifies the two
  Frobenius actions on `GL_{r+1}(K_w ⊗ L)`).
- `isModuleTopology_factorCommutant`, `finiteDimensional_factorCommutant`,
  `isModuleTopology_factorTwistedCommutant`, `finiteDimensional_factorTwistedCommutant`: the
  commutants are finite-dimensional over `ℚ_p` with their module topologies.
- `FactorSelfDualMeasures D ψ w y z my mz`: there is `l` with
  `my.map (factorCentralizerUnitsEquiv w y) = l • unitHaarOfAdditive (pairingSelfDualMeasure ψ B_y)`
  and
  `mz.map (factorTwistedCentralizerUnitsEquiv D w z) = l • unitHaarOfAdditive (pairingSelfDualMeasure ψ B'_z)`,
  for the two trace forms, with Borel σ-algebras on the commutants and their unit groups.

### The factor `l⁻¹`

For `X, Y` in the twisted commutant, the `L`-valued form `(Tr_{K_w/ℚ_p} ⊗ id_L)(tr(X Y))` is
fixed by Frobenius, so it takes values in `ℚ_p`. Its trace from `L` to `ℚ_p` is
`Tr_{(K_w ⊗ L)/ℚ_p}(tr(X Y))`, which is therefore `l` times it. So
`factorTwistedCommutantTraceForm` is this descended form. In particular, for `X, Y` in the image of
the commutant of `y` under base change and conjugation, it equals
`Tr_{K_w/ℚ_p}(tr(X Y))`. The two normalizations therefore correspond under the isomorphism of
centralizers used in the regular case.

## Statement

`UpperFactorSingularIdentityAt D hsplit F w`: for `b` as above, `y ∈ GL_{r+1}(K_w)` semisimple
(`IsSemisimpleMatrix`), `z ∈ GL_{r+1}(K_w ⊗ L)` with cyclic norm equal to `y`
(`cyclicNorm (factorFrobeniusOver D w) l z = baseChange y`), a character `ψ` of `ℚ_p`, right
invariant Haar measures `my`, `mz` on the centralizers with `FactorSelfDualMeasures`, and
compatible quotient measures `ny`, `nz`:

`orbitalIntegral y ny (b (Π factorTestFunction)) = (-1)^{len(C_y) - len(C'_z)} · sigmaOrbitalIntegral z nz (upperFactorFunction)`,

where `len` is the length of the algebra as a module over itself (`Module.length`).
`UpperFactorSingularIdentityStatement` asserts this at every upper factor of every split chart.

## Origin

This is the singular case of the comparison of orbital integrals in unramified base change for
`GL_{r+1}` (Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
Formula* (1989), Chapter 1, §3, Lemmas 3.4–3.7, printed pp. 24–27). The sign is the
Kottwitz sign `e(G_z)` of the inner form, `(-1)` to the difference of the split ranks, which are
the lengths of the two semisimple algebras. In the regular case both commutants are isomorphic
commutative algebras and the identity is the fundamental lemma in the form of
`upperFactor_twistedMatchingVia` (module `KottwitzSplitChartRegularIdentity`).
