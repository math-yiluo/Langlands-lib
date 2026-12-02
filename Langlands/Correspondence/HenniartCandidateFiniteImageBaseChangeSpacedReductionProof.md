# Finite-image compatibility from the global inputs, spaced Proposition 4.8 data

The module
`Langlands.Correspondence.HenniartCandidateFiniteImageBaseChangeSpacedReductionProof`
proves `CandidateFiniteImageBaseChangeSpacedReductionStatement.{uK, uW, uV, uP}`
as the theorem
`Langlands.Henniart.candidateFiniteImageBaseChangeSpacedReduction`,
at independent universe levels.

## The final step

`candidateFiniteImageBaseChangeSpacedReduction` takes the seven inputs and
applies the local evaluation `candidatePairFiniteImageReduction` (module
`Langlands.Correspondence.HenniartCandidatePairFiniteImageReductionProof`) to
the compatible candidate pairs given by the helper theorem
`certifiedCandidatePairCompatibility_of_spacedInputs`. The four further
hypotheses of the helper are discharged by the theorems
`exists_finiteGalois_pairedFactoring` (common finite Galois bound),
`henniartCyclicCommonBaseRealizationEven` (simultaneous CM realization over a
lower base of even real degree, module
`Langlands.Global.Arithmetic.HenniartCyclicCommonBaseRealizationEvenProof`),
`localRelativeWeilMapTower` (tower comparison of local-to-relative Weil maps)
and `harrisDatumCharacterRealizationExactStabilizerSpaced` (Hecke characters
with the exact-stabilizer datum and weights at distance at least two, module
`Langlands.Global.Arithmetic.HenniartHarrisDatumExactStabilizerSpacedProof`).

## The globalization

`certifiedCandidatePairCompatibility_of_spacedInputs` proves
`CertifiedCandidatePairCompatibilityStatement.{uK, uW, uV}` from the bound, the
CM realization of even real degree, the tower comparison, the spaced
character realization, the first six inputs, and the datum-carrying transfer
`Langlands.Global.HenniartMonomialCyclicTransferExactStabilizerStatement`. It
follows `certifiedCandidatePairCompatibility_of_globalInputs` of the module
`Langlands.Correspondence.HenniartCandidatePairGlobalizationTCProof`, which
uses Proposition 4.8 without the spacing clauses and the transfer
`HenniartMonomialCyclicTransferStatement` without datum; the differences are in
the choice of the Galois field, in the spacing clauses and in the lower
generators.

For a certified weak cyclic base change `Ch` of a prime cyclic step `S` and
finite quotients `qF`, `qE` of the two absolute Galois groups, the proof takes
the finite Galois bound `B` of the two factoring kernels over `S.base`, and
over `S.top` the extension `C` whose Weil subgroup is the pullback of that of
`B` (`exists_upperBound_comap`, a copy of a private lemma of the module
`Langlands.Correspondence.HenniartCandidatePairGlobalizationTCProof`). The
simultaneous CM realization gives CM fields `F`, `E` with places `v`, `w`
realizing `S`, the even real degree of `F` (hence of `E`, by
`Harris.HasEvenRealDegree.of_algebra`), and, for each subextension `D` of `B` (resp. of `C`), a
paired-place configuration of Harris (1998), Proposition 4.8: a CM field `DF D`
(resp. `DE D`), its normal closure `LF D` (resp. `LE D`) over `F` (resp. `E`),
an intermediate field `K₀` of `F/ℚ` and the place data
(`Harris.HasCommonBaseConfigurations`; the configuration includes
`IsNormalClosure F (DF D) (LF D)`).

The Galois field is `towerFamilyGaloisOverfield F E` of the family of the
normal closures `LF D` over the lower field and of the fields `DE D` over the
upper field. Thus each lower normal closure `LF D` is a subfield of the Galois
field `L`, and `DF D` maps to `L` through `LF D`, with the scalar towers
`F → DF D → LF D → L`.

Relative pole pairing gives positive isometries `TF`, `TE` of the generated
images, and `ΦF`, `ΦE` are the transported composite maps of Henniart (2000),
3.8; the composite-map input gives their Henniart properties.

## The lower generators

`realizeExact_includeUnitary_mem_of_induced` reduces coverage of the
finite-factoring span over `S.base` to the generators induced from characters
of the Weil groups of the subextensions `D` of `B`. For such a generator,
`exists_regularHeckeInduction_datum_at` (module
`Langlands.Global.Arithmetic.HenniartRegularHeckeInductionDatum`) gives a
relatively regular, conjugate-inverse Hecke character `ξ` of `DF D`, its weak
cuspidal induction `π` to `F`, the unique place of `DF D` above `v`, and the
reciprocity family, local characters and spaced exact-stabilizer datum
(`Harris.IsProposition48ExactStabilizerSpacedDatum`) of Proposition 4.8 for
`(F, DF D, LF D, ξ)`. It takes the even real degree of `F`, the spaced
character realization and the first input of the statement (the spaced
Proposition 4.8, `hHarris`). These are exactly the premises of
the datum-carrying transfer with `Lg = LF D`, applied over the cyclic extension
`E/F` inside `L`; it gives the enumeration of the weak cyclic base change of
`π` by associated representations of `W_{L/E}`.
`exists_candidatePairCompatibleSubmodule_inducedTC_of_transfer` (module
`Langlands.Correspondence.HenniartCyclicComparisonAssemblyDatumTC`) turns this
enumeration into a member of the comparison submodule
`candidatePairCompatibleSubmodule S Ch ΦF ΦE` whose exact realization is the
transported generator.

## The upper generators and the conclusion

The upper generators are treated as in
`certifiedCandidatePairCompatibility_of_globalInputs`, with
`exists_regularHeckeInduction_datum_at` over `E` (using the even real degree of
`E`; its datum is not used) in place of
`exists_regularHeckeInduction_realizeExactTC_at`:
with `exists_weilImage_realizeExact_monomialTC` it places each induced
generator over `S.top` in the transported Weil image of `E`; no transfer is
used there.
Injectivity of exact realization
(`Weil.realizeExact_includeUnitary_injective`) gives domain coverage for both
candidates, and `isCandidatePairBaseChangeCompatible_of_exact_cover` gives
compatibility of `Ch` with the pair on the prescribed lower span.

## Sources

- M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field,
  n < p*, Invent. Math. 134 (1998), 177–210 (`harris-1998-local-langlands`):
  Proposition 4.8 and its proof, printed pp. 201–203.
- G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n) sur
  un corps p-adique*, Invent. Math. 139 (2000), 439–455
  (`henniart-2000-simple-proof`): §§3.3–3.8, printed pp. 449–451; §§4.1–4.4,
  printed pp. 452–453.
- G. Henniart, *Sur la conjecture de Langlands locale pour GL_n*, J. Théor.
  Nombres Bordeaux 13 (2001) (`henniart-2001-langlands-locale-gln-jtnb`): §5.1,
  printed p. 177, and §5.5, printed pp. 178–179.
