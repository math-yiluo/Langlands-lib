# Elliptic orbital integrals of all pseudo-coefficients from those of one

Module `Langlands.BaseChange.EllipticPseudoCoefficientOrbitalReduction`, namespace
`Langlands.BaseChange`.

Throughout, `F : Type u` is a nonarchimedean local field (`[Field F] [ValuativeRel F]
[TopologicalSpace F] [IsNonarchimedeanLocalField F]`), `G = GL_n(F) = GeneralLinear n F` and
`Z = Subgroup.center G`. A test function is a `SchwartzBruhat G`; orbital integrals are
`orbitalIntegral γ νγ`, with the measure on `G_γ \ G` from `leftQuotientMeasurableSpace`.

## Main results

- `isOpen_ker_and_norm_eq_one_of_isSquareIntegrable`. If `π` is an irreducible representation
  of `G` with `JacquetLanglands.IsSquareIntegrable π` and `HasCentralCharacterRep π χ`, then
  the kernel of `χ` is open in `Z` and `‖χ z‖ = 1` for every `z ∈ Z`.

- `centralAverage_orbitalIntegral_eq_of_isPseudoCoefficient` (two pseudo-coefficients have the
  same central averages of orbital integrals). Let `F` have characteristic zero, `0 < n`, and
  let `G` carry instances `[MeasurableSpace G] [BorelSpace G] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G]`. Let `π` be an irreducible admissible
  square-integrable representation of `G` on a complex vector space in `Type uV`, let `χ` be a
  character of `Z`, let `μ` be a Haar measure on `G`, and let `f₁`, `f₂` be test functions
  with `IsPseudoCoefficient μ χ π hπ fᵢ`. Then for every Haar measure `μZ` on `Z`, every
  regular semisimple `γ`, every right-invariant Haar measure `μγ` on `glCentralizer γ` and
  every `νγ` with `IsCompatible (glCentralizer γ) μ μγ νγ`,

  `∫ z, χ(z) * orbitalIntegral γ νγ (fun x => f₁ (z * x)) ∂μZ =
    ∫ z, χ(z) * orbitalIntegral γ νγ (fun x => f₂ (z * x)) ∂μZ`.

  This is Henniart–Lemaire 2011, II.5.14, Corollaire 1 (second assertion), at `E = F`,
  `σ = 1`, applied to the central averages `fᵢ^χ(x) = ∫_Z χ(z) fᵢ(z x) dμZ(z)`.

- `ellipticPseudoCoefficientOrbital_of_existence`:
  `EllipticOrbitalPseudoCoefficientExistenceStatement.{u, uV} →
  EllipticPseudoCoefficientOrbitalStatement.{u, uV}`.

## Proof

### The central character of a discrete series

`isOpen_ker_and_norm_eq_one_of_isSquareIntegrable` takes a Haar measure on the central quotient
`G ⧸ Z` (`exists_isHaarMeasure_centralQuotient`, module
`Langlands.JacquetLanglands.EssentiallySquareIntegrable`). Square-integrability modulo the
centre for that measure supplies a `UnitaryCentralCharacter` of `π` (module
`Langlands.Representation.MatrixCoefficient.ModuloCenter`): a character of `Z` with open
kernel and values of absolute value `1` by which `Z` acts. An irreducible representation is
nonzero, since it is a simple module over the group algebra; comparing the two actions of `z`
on a nonzero vector shows that this character is `χ`.

### Two pseudo-coefficients

`centralAverage_orbitalIntegral_eq_of_isPseudoCoefficient` applies
`centralAverage_orbitalIntegral_eq_of_temperedTraces` (module
`Langlands.BaseChange.CentralCharacterOrbitalDensity`: two test functions with the same traces
at every irreducible admissible tempered representation with central character `χ` have the
same `χ`-weighted central averages of orbital integrals at every regular semisimple element).
Its hypotheses on `χ`, open kernel and absolute value `1`, come from the previous theorem.
Let `π'` be an irreducible admissible tempered representation with central character `χ`. If
`π'` is isomorphic to `π`, its trace at `fᵢ` equals the trace of `π` at `fᵢ`
(`Character.distribution_eq_of_equiv`, module
`Langlands.Representation.Character.WeightedTest`), which is `1` for both `i`. Otherwise both
traces are `0` by the definition of `IsPseudoCoefficient`.

### The reduction

`ellipticPseudoCoefficientOrbital_of_existence` sets up the local instances of
`EllipticPseudoCoefficientOrbitalStatement` (the Borel σ-algebra on `G` and the instances
`LocalFieldTopology.generalLinear_t2Space`, `generalLinear_locallyCompactSpace` and
`generalLinear_totallyDisconnectedSpace`). Given `π`, `χ`, `μ` and a pseudo-coefficient `f`,
`EllipticOrbitalPseudoCoefficientExistenceStatement` supplies a pseudo-coefficient `f₀` of `π`
relative to `μ` and, for the given `μZ`, regular elliptic `γ`, `μγ`, `νγ` and character value
`θ`, a real `c > 0` with

  `∫ z, χ(z) * orbitalIntegral γ νγ (fun x => f₀ (z * x)) ∂μZ = c * star θ`.

A regular elliptic element is regular semisimple (`IsRegularElliptic.isRegularSemisimple`), so
the previous theorem replaces `f₀` by `f` on the left side, with the same `c`. The hypothesis
`OrbitalIntegralsVanishOffElliptic μ ⇑f` of the target is not used.

## Sources

- Guy Henniart and Bertrand Lemaire, *Changement de base et induction automorphe pour `GL_n` en
  caractéristique non nulle*, Mém. Soc. Math. Fr. 124 (2011). Retained source
  `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61` (PDF page =
  printed page + 8). II.5.14, Corollaire 1 (printed p. 115): two pseudo-coefficients of a
  σ-discrete series have the same σ-orbital integrals at the σ-regular elements. HL deduce it
  from II.5.14, Proposition 1 (2), which they prove by a global argument; the density theorem
  used here is proved locally in the module `Langlands.BaseChange.CentralCharacterOrbitalDensity`.
