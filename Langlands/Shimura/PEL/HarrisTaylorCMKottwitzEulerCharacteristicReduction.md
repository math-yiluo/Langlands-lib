# Euler–Poincaré integrality from the Betti tower

`cmHarrisKottwitzEulerCharacteristic_of_statements` reduces
`CMHarrisKottwitzEulerCharacteristicStatement` in rank `n = r + 1` to four
inputs. `CMHarrisComplexUniformizationStatement` supplies a single finite
index type `I` for the copies of the complex Shimura tower.
`CMHarrisLambdaBettiNaturalityStatement` compares the `λ`-adic tower with
the Betti tower with coefficients in `K` extended to `K_λ`.
`CMHarrisBettiTowerMatsushimaStatement` identifies the complex Betti tower
representation with the sum of `I` copies of the automorphic cohomology.
`CMHarrisAutomorphicKottwitzEulerCharacteristicStatement` gives the
integral multiple of `n` for the automorphic alternating sum.

## Comparison in each degree

Fix the ordinary level `J = inverseOpposite U.obj` and an embedding
`K → ℂ`. In degree `i`, write `M^i` for the direct sum over positive real
scalar characters of the automorphic relative Lie algebra cohomology
representations. `finrank_cmHarrisLambdaTowerHeckeMultiplicity_eq_card_mul`
proves that

`finrank_{K_λ} W^i(π_f)_λ =
  Nat.card I · finrank_ℂ Hom_{𝓗(J)}((π_f ⊗_K ℂ)^J, (M^i)^J)`.

`finrank_towerHeckeMultiplicity_self` removes the extension to the tower's
own coefficient field by transporting the Hom space along
`fixedVectorsSelfExtensionHeckeEquiv`. To compare with the Betti tower
with coefficients in `K`, the proof uses the fixed-vector isomorphisms from
`HarrisTaylorCMSmallLevelHeckeScalarComparison`. Admissibility makes the
source `π_f^J` finite-dimensional. Compatibility with the double-coset
operators then gives the same Hom dimension after extension to `K_λ` and
to `ℂ`, by `finrank_heckeHom_of_baseChange` in `LevelHeckeHomFinrank`.

The Matsushima equivalence transports the complex Hom space to the fixed
vectors of the direct sum indexed by pairs of a copy and a character.
`finrank_heckeHom_fixedVectors_of_equiv_quotientDirectSum_copies` uses
`fixedVectorsHeckeEquiv` and the finite-copy formula of `LevelHeckeHomFinrank`
to extract the factor `Nat.card I`.

## Alternating sum

The proof chooses the embedding `K → ℂ` using `IsAlgClosed.lift` and takes
the automorphic witness `a` at level `J`. It casts the degreewise
identities to `ℤ`, multiplies them by `(-1)^i`, and sums over
`Fin (2 * (n - 1) + 1)`. The automorphic alternating sum is `n · a`, so the
witness for all `ℓ` and `λ` is `(Nat.card I : ℤ) · a`.

The decomposition into copies is the one used in Harris–Taylor,
*The Geometry and Cohomology of Some Simple Shimura Varieties*, III.1,
printed p. 92. The alternating-sum argument combines the Betti comparison
and Matsushima's formula with Kottwitz, *On the λ-adic representations
associated to some simple Shimura varieties*, §§1 and 3–4, especially
Lemma 4.2 on printed pp. 660–661. The proof uses the four statements above
as hypotheses.
