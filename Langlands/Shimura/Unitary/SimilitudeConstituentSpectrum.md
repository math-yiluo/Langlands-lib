# Base-change spectra of similitude constituents of a closed irreducible summand

Module `Langlands.Shimura.Unitary.SimilitudeConstituentSpectrum`, namespace
`Langlands.Shimura.CentralSimpleUnitaryData`.

## Setting

`D` is a central simple unitary datum of rank `n = r + 1` over the CM field `K` with totally
real subfield `E`. `G` is its similitude group and `G₀` its unitary group
`D.rationalUnitaryGroupScheme`. `T₀` is a closed irreducible subrepresentation
(`HarrisClozel.IsClosedIrreducible`) of the right regular representation of `G₀(𝔸)` on
`L²(G₀(ℚ)\G₀(𝔸))`. Fix a rational prime `p` unramified in `K` with an unramified chart `c`
of `G` at `p`. Let `τ_p` be an irreducible admissible complex representation of `G₀(ℚ_p)`
that embeds into `T₀` at `p`. Suppose its unramified base change has the spectra of a family
`π_u` of local representations of `GL_n(K_u)` at the places `u` of `K` above `p`
(`IsUnramifiedBaseChange c τ_p π`). Thus `τ_p` has a nonzero vector fixed by `unitaryLevel c`
and is a subquotient of `unitaryPrincipalSeries c ξ'` for an unramified character `ξ'` of
`unitaryTorus c`. Each `π_u` has the spherical Hecke spectrum
`unitaryBaseChangeEigenvalues c ξ' u`.

Three statements are hypotheses of the theorems below:

* `D.SimilitudeRestrictionConstituentStatement` (restriction constituents);
* `HarrisClozel.ClosedIrreducibleFiniteConstituentUniquenessStatement` (any two irreducible
  admissible representations of `G₀(ℚ_p)` that embed into the same `T₀` at `p` are isomorphic);
* `D.UnitaryRestrictedSphericalMatchingStatement` (restricted spherical matching).

## Contents

* `hasSphericalHeckeSpectrum_baseChangeEigenvalues_of_constituent`: let `π` be an irreducible
  admissible complex representation of `G(ℚ_p)` with a nonzero `G₀(ℚ_p)`-map from its
  restriction to `T₀`. Suppose `π` is a subquotient of the unramified principal series of an
  unramified character `ξ` of the chart torus. Then every `π_u` has the spherical Hecke
  spectrum `c.baseChangeEigenvalues ξ u`.
* `baseChangeEigenvalues_algHom_eq_eigenvalues`: the case of the local components
  `P.localComponent u` of a cuspidal spectral presentation `P`. Let `π_p` be a smooth
  representation of `G(ℚ_p)` over a field `k` with `k → ℂ`, such that `ℂ ⊗_k π_p` is
  irreducible, admissible and maps nontrivially, after restriction to `G₀(ℚ_p)`, into `T₀`.
  Then for every principal-series parameter `ξ` of `π_p` over `k̄`
  (`UnramifiedChart.HasPrincipalSeriesParameter`), every `k`-embedding `emb : k̄ → ℂ` and every
  place `u` above `p` outside the exceptional set of `P` at which `P.localComponent u` is
  irreducible and admissible, the base-change spectrum of `emb ∘ ξ` at `u` is the spectrum
  `P.spectralSystem.eigenvalues u` of `P`.

## Proofs

For the first theorem, the restriction constituents statement gives an irreducible
admissible representation `τ` of `G₀(ℚ_p)` that embeds into `T₀` at `p` and is a subquotient
of the restriction of `π`. By uniqueness `τ ≅ τ_p`. Restriction preserves subquotients and
subquotients compose (`IsSubquotientOf.comp`, `IsSubquotientOf.trans`, `IsSubquotientOf.of_equiv`,
module `Langlands.Shimura.Unitary.PrincipalSeriesScalarExtension`). This gives `τ_p` a second
subquotient presentation in the restriction of `c.principalSeries ξ` to `G₀(ℚ_p)`. The
restricted spherical matching identifies `c.baseChangeEigenvalues ξ u` with
`unitaryBaseChangeEigenvalues c ξ' u`, the spectrum of `π_u`.

For the second theorem, make `ℂ` a `k̄`-algebra through `emb`. A principal-series parameter
gives `k̄ ⊗_k π_p` as a subquotient of the principal series of `ξ` over `k̄`. By
`UnramifiedChart.isSubquotientOf_principalSeries_scalarExtension` (same module as above),
`ℂ ⊗_k π_p` is a subquotient of the principal series of `emb ∘ ξ`, which is again unramified.
The first theorem gives the spectrum `c.baseChangeEigenvalues (emb ∘ ξ) u` for
`P.localComponent u`. The presentation gives the spectrum `P.spectralSystem.eigenvalues u` for
the same irreducible admissible representation. Spherical spectra of irreducible admissible
local components are unique (`LocalRealization.eq_of_hasSphericalHeckeSpectrum`).

## Origin

Clozel compares the similitude and unitary groups by restriction at unramified places
in (5.17), p. 138. Then the unramified base change of the unitary parameter gives
the `GL_n` components in (5.21)–(5.22), p. 140. The proof here derives equality of
the spectra associated to the two principal-series parameters from the three stated
hypotheses. [Clozel, Publ. Math. IHÉS 73 (1991), §5.2](https://www.numdam.org/item/PMIHES_1991__73__97_0/).
