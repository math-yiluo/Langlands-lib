# Scalar extension of the transported Betti lattice

`Langlands.Shimura.PEL.HarrisTaylorCMBettiLatticeScalarExtension` (namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`) identifies the extension of
scalars of Harris's transported coefficient lattice to the completion of the
coefficient field at a place `l` above `p` with the completed rational
coefficient space at `l`.

## Setting

`ρ` is an algebraic representation on a finite-dimensional `K`-vector space `W`
of the base change to `K` of the group of the unitary data `D`, `p` a finite
place of `ℚ` and `U` a small level. `R = HarrisCoefficientIntegers K p` is the
product of the completed integers of `K` at the places above `p`, `ℓ` the
residue characteristic of `p`, and `V = (K ⊗ ℚ_p) ⊗_K W`. For a finite-adelic
point `g`, `cmHarrisBettiLattice D ρ p U g` (Library module
`Langlands.Shimura.PEL.HarrisTaylorCMBettiLattice`) is the image of Harris's
lattice `harrisLattice ρ p` of the level under the adelic action of `g`. For a
place `l` in `FinitePlacesAbove K p`, `S` is the completion of `K` at `l`, an
`R`-algebra through the `l`-component (`harrisCoefficientComponentAlgebra`),
and `Vₗ = S ⊗_K W`.

## Main declarations

- `cmHarrisBettiLattice_exists_prime_pow_smul`: every vector of `V` lies in the
  transported lattice after multiplication by a power of `ℓ`.
- `cmHarrisBettiLatticeComponent D ρ p U l g`: the `R`-linear map from the
  transported lattice to `Vₗ` taking the `l`-component of a vector under the
  Library decomposition `harrisCoefficientEquiv` of `V` into its components at
  the places above `p`; `cmHarrisBettiLatticeComponent_apply` records it.
- `cmHarrisBettiLatticeComponent_isLocalizedModule`: this map is a localization
  at the powers of the element `d = harrisCoefficientComponentPrime K p l` of
  `R`, which is `ℓ` at `l` and `0` at every other place above `p`
  (`Pi.single l ℓ`).
- `cmHarrisBettiLatticeScalarExtension D ρ p U l g`: the resulting `S`-linear
  equivalence `S ⊗_R Λ(g) ≃ Vₗ`, and `cmHarrisBettiLatticeScalarExtension_tmul`:
  a pure tensor `a ⊗ x` goes to `a` times the `l`-component of `x`.

## Proof

The lattice spans `V` over `K ⊗ ℚ_p` (it is a lattice in the sense of
`Submodule.IsLattice`), and `K ⊗ ℚ_p`, identified by `harrisCoefficientRingEquiv`
with the product of the completed fields, is the localization of `R` at `ℓ`
(`harrisCoefficientFields_isLocalizationAway_prime`), so clearing denominators
in a spanning combination puts `ℓ^j v` in the lattice; the transported version
follows by applying the adelic action. For the localization property: `S` is
the localization of `R` at `d` (`harrisCoefficientComponent_isLocalizationAway`),
so `d` acts invertibly on `Vₗ`. A vector `z` of `Vₗ` lifts to the vector of `V`
supported at `l`; a power of `ℓ` moves the lift into the lattice, and the
corresponding power of `d` multiplies `z` by the same power of `ℓ`. If two
lattice vectors have the same `l`-component, multiplication by `d` makes them
equal, because `d` is `ℓ` at `l` and `0` at the other places. A
localization map is a base change (`IsLocalizedModule.isBaseChange`), which
gives the equivalence.
