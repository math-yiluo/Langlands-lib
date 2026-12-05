# The similitude transfer from a rational cohomological occurrence

Module `Langlands.Shimura.PEL.RightFrame.HarrisClozelOccurrenceTransfer`, namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame`.

## Transfer character

For an extension of number fields `F/L` and a Hecke character `ω` of `L`,
`clozelTransferHeckeCharacter (F := F) ω` is the character on the idele class group of `F`
obtained by applying `ω` to the norm to `L` and conjugating the value. In the occurrence theorem,
`ω` is the scalar character of the similitude finite part. The norm and conjugation put its
values in the orientation of the right-frame spectrum.

## Statement

`isClozelSimilitudeTransfer_of_occurrence` is stated for central simple unitary data `D` of
rank `n = r + 1` over the CM field `F` (totally real subfield `E`), with Harris signature
charts `C` for Harris's CM-type section `Φ` relative to the imaginary quadratic field
`L ⊆ F`. `G` is the similitude group and `G₀` the unitary group
`D.rationalUnitaryGroupScheme`.

1. The statements `D.SimilitudeRestrictionConstituentStatement`,
   `HarrisClozel.ClosedIrreducibleFiniteConstituentUniquenessStatement` (for `G₀`),
   `D.UnitaryRestrictedSphericalMatchingStatement` and
   `KottwitzLocal.FramePolynomialExistenceStatement` (for `D` and `Φ`).
2. The adelic quotient of `F` is compact. Given the central-split-torus character statement
   and connected reductivity of `G₀`, let `T₀` be a closed irreducible summand of
   `L²(G₀(ℚ)\G₀(𝔸))`. Assume `3 ≤ r + 1` or that `E` has a real place other than
   `C.distinguished`.
3. `P` is a cuspidal spectral presentation of a cuspidal realization `S` of `GL_{r+1}` over `F`,
   with a unitary form `b`, all of whose local components are irreducible and admissible.
4. `K` is a number field with `K → ℂ`, `π_f` is a representation of `G(𝔸_f)` over `K`, and `ρ`
   is a coefficient system of `G` over `K`. `U` is a small level of `D` (`SmallCMLevel D`).
   They satisfy:
   * `π_f` is admissible, `ℂ ⊗_K π_f` is irreducible, `ρ` is irreducible over `K̄` and of
     regular highest weight;
   * there is an algebraic Hecke character `ω` of `L` such that every imaginary quadratic scalar
     `y ∈ L_u^×` (through `D.clozelCMScalarIdeles L`) acts on `ℂ ⊗_K π_f` as `ω_u(y)`;
   * for every prime `p` and every factorization `π_f ≅ π_p ⊗ π^p` along
     `G(𝔸_f) ≅ G(ℚ_p) × G(𝔸_f^p)`, there is a nonzero `G₀(ℚ_p)`-map from `ℂ ⊗_K π_p`, restricted
     along `D.unitaryLocalInclusion`, to `T₀` at `p`;
   * some nonzero vector of `π_f` is fixed by the level `(inverseOpposite U.obj).subgroup` of
     `U`.
5. There is a finite set `S₀` of primes such that for every prime `p ∉ S₀` unramified in `F`
   and every unramified chart `c` at `p` whose level is the `p`-component of the level of `U`,
   `T₀` contains an irreducible admissible constituent `τ_p` of `G₀(ℚ_p)`. Its unramified
   base-change spectra equal the spectra of the local components of `P` at all places
   above `p` (`CentralSimpleUnitaryData.IsUnramifiedBaseChange`).

Conclusion:

`IsClozelSimilitudeTransfer D C S.isoClass (clozelFrameEmbedding (K → ℂ)) π_f ρ U`

(`Langlands.Shimura.PEL.RightFrame.HarrisClozelSimilitudeTransferStatement`). It holds with:

* the finite set `S₀ ∪ Sω`, where `Sω` is a finite set of primes outside which `ω` is
  unramified;
* the Hecke character `μ = clozelTransferHeckeCharacter (F := F) ω`;
* the spectral system `s = P.spectralSystem`.

## Proof

* **Global clauses.** Admissibility, the irreducibility of `ρ` and the regular highest weight
  are hypotheses. Irreducibility over `K̄` follows from irreducibility over `ℂ` through
  `K̄ → ℂ`, an embedding over `K` (`IsAlgClosed.lift`), by
  `Langlands.isIrreducible_baseChange_of_tower`
  (`Langlands.Representation.Smooth.FieldExtensionReflection`).
* **The character and the spectrum.** `μ` is algebraic by `Harris.isAlgebraic_normComp`
  (`Langlands.Global.Arithmetic.HeckeNormCompAlgebraic`) and
  `isAlgebraic_clozelConjugateHeckeCharacter`. `s` is a spectral system of the class of `S`
  because it is the system of the presentation `P` of `S`. `Sω` is given by
  `KottwitzDual.exists_finset_isUnramifiedAt_rationalPrime`.
* **At a good prime.** Let `p₀ ∉ S₀ ∪ Sω` be unramified in `F`, `c` a chart whose level is the
  `p₀`-component of the level of `U`, `π_f ≅ π_{p₀} ⊗ π^{p₀}`, and `θ : ℂ → ℚ̄_{p₀}` with
  `w = harrisPlace p₀ θ (Φ C.distinguished)` outside the exceptional set of `s`.
  - The fixed vector makes the fixed vectors of `π_f` at the level of `U` nonzero, so
    `π_{p₀}` is spherical and irreducible over `K̄` (`isSphericalIrreducible_of_fixedVectors_ne_bot`)
    and admissible (`isAdmissible_localComponent`).
  - A square root of `p₀` in `K̄` exists (`KottwitzDual.nonempty_sqrtPrime_algebraicClosure`).
    The frame-polynomial existence statement then gives a right-frame Kottwitz polynomial of
    `π_{p₀}`.
  - For the roots, `ℂ ⊗_K π_{p₀}` is irreducible: the scalar extension of `π_f` is irreducible,
    and so is that of `π_{p₀} ⊗ π^{p₀}` (`KottwitzUnramified.scalarExtensionEquiv`,
    `KottwitzUnramified.isIrreducible_of_repEquiv`). Hence so is the local factor
    (`isIrreducible_baseChange_of_tprod`).
  - `ℂ ⊗_K π_{p₀}` is admissible: scalar extension preserves smoothness
    (`Langlands.Cohomology.isSmooth_baseChangeRepresentation`) and finite-dimensionality of
    fixed vectors (`finite_fixedVectors_baseChangeHom`).
  - Hypothesis 5 at `p₀ ∉ S₀` gives `τ_{p₀}`. Since `p₀ ∉ Sω`, `ω` is unramified at the place
    of `L` below `w`. The roots are then those of
    `KottwitzDual.roots_map_clozelFrameEmbedding_of_similitudeConstituent`
    (`Langlands.Shimura.PEL.RightFrame.HarrisClozelGoodPrimeRoots`), with `q_w^{r/2}` and the
    spectrum of `P` at `w`. The statement of `IsClozelSimilitudeTransfer` reads the spectrum as
    a multiset of complex numbers, so the multiset of units is mapped to `ℂ`
    (`Multiset.bind_singleton`, `Multiset.map_map`).

## Origin

Clozel passes to the similitude group in Lemma 5.6 and (5.17)–(5.18), pp. 137–139.
The unitary parameters give the `GL_n` components in (5.21)–(5.22), p. 140. The
unramified calculation in (5.24)–(5.31), pp. 140–141, and the CM modification in §5.3,
pp. 142–144, give the central character and local comparison used here.
[Clozel, Publ. Math. IHÉS 73 (1991), §5.2–5.3](https://www.numdam.org/item/PMIHES_1991__73__97_0/).

Given the rational occurrence data, the proof derives the transfer predicate by using the
level to obtain spherical local components and applying the good-prime root computation with a
single conjugated norm character.
