# Assembly of the geometric endpoint of Harris's Theorem 1.2 with multiplicity

The module `Langlands.Shimura.PEL.RightFrame.HarrisEvenGeometricMultiplicityAssemblyStatement`
states five `Prop`-valued definitions in the namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame`. Three of them quantify a
statement of the Kottwitz modules over every datum. The fourth,
`HarrisEvenGeometricMultiplicityUniverseZeroStatement`, is the geometric endpoint
`Langlands.GaloisRepresentation.HarrisEvenGeometricMultiplicityStatement` (module
`Langlands.Galois.HarrisEvenGeometricMultiplicityStatement`) for CM fields in universe
`0`. The fifth, `HarrisEvenGeometricMultiplicityAssemblyStatement`, says that the fourth
follows from the one-place division datum and the first three. The module proves none of
them.

## The datum of the Kottwitz modules

A *Kottwitz datum* is the data of the variable blocks of the modules
`Langlands.Shimura.PEL.RightFrame.HarrisClozelSimilitudeTransferStatement` and
`Langlands.Shimura.PEL.RightFrame.HarrisMiddleDegreeGaloisStatement`, all in universe `0`:

- a totally real number field `E`, a CM field `F` quadratic over `E`, a ring `A` that is an
  algebra over `ℚ`, `E` and `F` with compatible scalar towers, and a central simple
  algebra with an involution of the second kind
  `D : CentralSimpleUnitaryData E F A (r + 1)` of rank `n = r + 1`;
- a CM field `L` quadratic over `ℚ` with an algebra map `L → F`, an embedding
  `τ₀ : L → ℂ` and Harris's signature charts
  `C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) (harrisCMSection E (algebraMap L F) τ₀)`;
- `A` finite-dimensional over `ℚ`;
- the fourteen prerequisites of the PEL moduli problem (`preservation`, `composition`,
  `unitCoherence`, `associativity`, `comparison`, `symmetry`, `stability`, `square`,
  `universality`, `dualityNaturality`, `polarizationStability`, `compatibility`, `h`,
  `htor`);
- a representability witness `q : CMRepresentabilityStatement D C …`, the relative dual
  scheme statements `existence : RelativeDualSchemeExistenceStatement.{0}` and
  `geometry : RelativeDualSchemeGeometryStatement.{0}`, and coarse rigidity
  `hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C … U.obj` at every small
  level.

These define the tower `cmGeometricSchemeTower` and its `λ`-adic cohomology. The
prerequisites, `q`, `existence`, `geometry` and `hRigid` are proofs of propositions, so a
statement quantified over all of them says the same as its instance at any particular
proofs.

## The statements on every datum

- `DivisionCMRepresentabilityEveryDatumStatement`: for every datum as above, of any rank
  `n`, without `q`, `existence`, `geometry`, `hRigid` and without the finiteness of `A`,
  `DivisionCMRepresentabilityStatement D C …` (module
  `Langlands.Shimura.PEL.HarrisTaylorCMDivisionRepresentabilityStatement`): if `D` is a
  division algebra, then `CMRepresentabilityStatement D C …`, the representability of the
  normalized CM moduli problem by a smooth projective scheme at every sufficiently small
  level. These binders are exactly those of `DivisionCMRepresentabilityStatement`.
- `ClozelMiddleDegreeOccurrenceEveryDatumStatement.{wS, wR}`: for every Kottwitz datum,
  `ClozelMiddleDegreeOccurrenceStatement.{wS, wR} D C … q existence geometry hRigid`
  (Clozel's transfer to the similitude group with the occurrence of its finite part in
  the middle degree; module
  `Langlands.Shimura.PEL.RightFrame.HarrisClozelSimilitudeTransferStatement`).
- `HarrisMiddleDegreeGaloisEveryDatumStatement.{wS, wR, uV}`: for every Kottwitz datum,
  `HarrisMiddleDegreeGaloisStatement.{wS, wR, uV} D C … q existence geometry hRigid` (the
  Galois representation of a transfer output that occurs in the middle degree, in
  Clozel's arithmetic normalization with a positive multiplicity; module
  `Langlands.Shimura.PEL.RightFrame.HarrisMiddleDegreeGaloisStatement`).

The universes `wS` and `wR` are those of the derived categories of the étale module
sheaves of the levels and of the modules over the coefficient integers; `uV` is the
universe of the carrier of the Galois representation.

## The endpoint in universe `0`

`HarrisEvenGeometricMultiplicityUniverseZeroStatement.{uV, uW}` is
`HarrisEvenGeometricMultiplicityStatement.{0, uV, uW}`: the endpoint for CM fields
`E : Type`, Galois representations with carriers in `uV`, and presentations with local
factors in `uW` attaching the spectra. The Kottwitz modules and the one-place datum have
their fields and algebras in `Type`, so this is the form of the endpoint that the
statements below give. The Library theorem `harris1998Multiplicity_of_evenGeometric`
turns it, with `GaloisSemisimplificationStatement.{0, 0, uV}`, into
`Harris1998Theorem12CuspidalMultiplicityStatement.{0, uV, uW}`, the universes at which
the module `Langlands.Global.Arithmetic.HarrisProposition48MultiplicityStatement` takes
that statement (with `uW = uV`).

## The assembly statement

`HarrisEvenGeometricMultiplicityAssemblyStatement.{uV, uW}` is the implication

1. `Langlands.Shimura.FiniteUnitary.HarrisEvenOnePlaceDatumStatement` (module
   `Langlands.Shimura.Unitary.HarrisEvenOnePlaceDatumStatement`);
2. `DivisionCMRepresentabilityEveryDatumStatement`;
3. `ClozelMiddleDegreeOccurrenceEveryDatumStatement.{1, 1}`;
4. `HarrisMiddleDegreeGaloisEveryDatumStatement.{1, 1, uV}`

together imply `HarrisEvenGeometricMultiplicityUniverseZeroStatement.{uV, uW}`.

Mathlib's `HasDerivedCategory.standard C`, for a category `C : Type u` with morphisms in
`Type v`, is a `HasDerivedCategory.{max u v} C` instance. For the module sheaves
`EtaleDerivedSections.ModuleSheaf` of the levels of the tower (a scheme in `Scheme.{0}`,
values in `ModuleCat.{0}`) and for `ModuleCat.{0}` of the coefficient integers, this
universe is `1`. Hence the universe arguments `1, 1` in items 3 and 4.

## Intended derivation

Let `E`, `E₀`, `K₀`, `r`, `c`, `v`, `ℓ` and `ιℓ` be as in the endpoint, with `E : Type`.

1. *Datum.* Item 1 gives the quadratic extension `E/E₀`, `K₀` CM and quadratic over `ℚ`,
   an algebra `A` finite over `ℚ` with a division involution datum
   `D : CentralSimpleUnitaryData E₀ E A (r + 1)`, a complex embedding `e` of `E` and
   Harris's charts `C` for `harrisCMSection E₀ (algebraMap K₀ E) (e ∘ (K₀ → E))`.
   With `v₀` the place of `E₀` below `v`, it also gives: a real place of `E₀` other than
   the distinguished one, `v₀` split in `E`, the algebra divided above `v₀`, `D`
   quasi-split at the other finite places of `E₀`, and `v` above `v₀`.
   In the Kottwitz modules the totally real field is `E₀`, the CM field is `E` and the
   imaginary quadratic field is `K₀`.
2. *Tower data.* Take the Library's proofs of the fourteen prerequisites
   (`pullbackTensorComparisonIsIso`, `pullbackTensorComposition`,
   `pullbackTensorUnitCoherence`, `explicitPullbackTensorAssociativity`,
   `tensorMonoidalLeftUnitorComparison` and `pullbackTensorSymmetry` in
   `Langlands.Scheme.Modules`; `picardZeroPullback`, `mumfordBundlePicardZero`,
   `picardZeroUniversalBaseChange`, `dualAbelianBaseChangeNaturality`,
   `polarizationBaseChange`, `relativeFiniteWeilTransition` and `torsionFiniteEtale` in
   `Langlands.AbelianScheme`; `rationalProfiniteIntegerAdeleComparison` in
   `Langlands.Global`), with `relativeDualSchemeExistence` and
   `relativeDualSchemeGeometry` (namespace `Langlands.AbelianScheme`) for the relative
   dual scheme, all at universe `0`.
   Item 2 with the division of `D` gives `q`. Coarse rigidity at every small level is
   `CMSmallLevelRigidityStatement.rigid` applied to the theorem `cmSmallLevelRigidity`.
3. *One presentation in universe `0`.* The endpoint gives a supercuspidal component of
   `c` at `v` through a presentation with local factors in `uW`. The theorem
   `cuspidalAllLocalIrreduciblePresentationExistence` gives a presentation of the same
   realization with factors in universe `0`, irreducible and admissible at every finite
   place. `CuspidalSpectralPresentation.localComponent_isoClass_eq` and
   `LocalRealization.IsSupercuspidal.of_isoClass_eq` make it supercuspidal at `v`, so
   `HasSupercuspidalComponent.{0, 0} c v`.
4. *Transfer and occurrence.* Item 3 at this datum, with the second real place, gives a
   number field `K`, `j : K → ℂ`, a finite part `π_f`, a coefficient system `ρ` and a
   small level `U` with `IsClozelSimilitudeTransfer D C c j π_f ρ U` and the occurrence
   `CMHarrisMiddleDegreeOccurs.{1, 1} … ρ π_f U`.
5. *Galois representation.* Item 4 at the same datum and output, with the
   derived-category instances `HasDerivedCategory.standard`, gives `a > 0` and
   `R : Objects.{0, 0, uV} E ℚ̄_ℓ` of dimension `a (r + 1)` with
   `IsClozelAssociatedAt.{0, 0, uV, 0} c ιℓ R a`.
6. *Raising the factor universe.* The spectrum `s` of this conclusion is attached through
   a presentation with factors in universe `0`;
   `CuspidalSpectralPresentation.universeLift` raises the factors to `uW` and keeps the
   spectrum (`CuspidalSpectralPresentation.universeLift_spectralSystem`). This gives
   `HasSpectralSystem.{0, uW} c s` and hence `IsClozelAssociatedAt.{0, 0, uV, uW}`, the
   conclusion of the endpoint.

This is Clozel's proof of Théorème 5.7 (§5.3, printed pp. 142–144), on the model of
Théorème 5.3 (printed pp. 141–142), for the field and the division algebra of Harris's
construction (Harris 1997, §1, printed pp. 79–80, and §2, printed pp. 88–89). The
statement of the endpoint is the geometric part of the form with multiplicity in
Henniart 2001, §5.5 (printed pp. 178–179).

## Sources

- L. Clozel, *Représentations galoisiennes associées aux représentations automorphes
  autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991): the end of the proof of
  Théorème 5.3, printed pp. 141–142, and §5.3 with Théorème 5.7, printed pp. 142–144.
  Registered `clozel-1991-selfdual-galois`.
- M. Harris, *Supercuspidal representations in the cohomology of Drinfel'd upper half
  spaces; elaboration of Carayol's program*, Invent. Math. 129 (1997): §1, printed
  pp. 79–80, and §2, printed pp. 88–89. Registered `harris-1997-drinfeld-cohomology`.
- G. Henniart, *Sur la conjecture de Langlands locale pour `GL_n`*, J. Théor. Nombres
  Bordeaux 13 (2001): §5.5, printed pp. 178–179. Registered
  `henniart-2001-langlands-locale-gln-jtnb`.
