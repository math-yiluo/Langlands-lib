# Corollary II.2.6 of Kazhdan–Patterson at finite completions, from its inputs

The module
`Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerExistenceCompletionReduction` proves
`kpExceptionalWhittakerExistenceCompletion_of_inputs`. This theorem derives
`KPExceptionalWhittakerExistenceCompletionStatement` from twelve hypotheses.
The statement is Corollary II.2.6 of D. A. Kazhdan and
S. J. Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), p. 127) at the finite
completions \(K_v\) of totally imaginary number fields \(K\) containing the \(n\)-th roots of
unity. The module does not prove the corollary outright: its conclusion depends on the
hypotheses below.

## The hypotheses

The global assertions in the following list use only Eisenstein sections whose translates
under the preimage of the standard archimedean compact subgroup span a finite-dimensional
space. The local assertion has no such restriction.

- `h35 : KPExceptionalWhittakerDimensionStatement` (Theorem I.3.5);
- `h21 : KPThetaFiniteComponentKFiniteStatement` (Theorem II.2.1);
- `h25 : KPThetaWhittakerCriteriaKFiniteStatement` (Theorem II.2.5);
- `hRes : KPExceptionalResidueKFiniteStatement` (the residues \(\theta\) at the exceptional points);
- `hCont : KPEisensteinContinuationKFiniteStatement` (the continuation of the Eisenstein series).

Classical input:

- `hΛ : Langlands.Global.HeckeCompletedLFunctionExistenceStatement` (completed L-functions of
  Hecke characters).

The steps that Kazhdan and Patterson leave implicit when they pass from the local field to a
global field and back:

- `hKer : KPFinitePlaceKernelGlobalizationStatement`;
- `hStr : KPNumberFieldCoverTopologyStatement`;
- `hGlob : KPExceptionalGlobalizationStatement`;
- `hLoc : KPExceptionalLocalComponentStatement`;
- `hWh : KPThetaLocalWhittakerStatement`;
- `hInv : KPExceptionalWhittakerInverseSymbolStatement`.

## The declarations

- `kpFinitePlace_residueNormalizedAbsoluteValue_natCast_of_adicAbv_eq_one`: if \(|n|_w = 1\) at a finite place
  `w`, the residue-normalized absolute value of `n` in \(K_w\) is `1`.
- `kpFinitePlaceArithmeticPairing_eq_hilbert` (by `rfl`): `kpFinitePlaceArithmeticPairing hζ v` is
  `KTheory.hilbertNormResiduePairing` of \(K_v\).
- `kpFinitePlaceHilbertPairing_eq_inv`: the pairing
  `WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v` is `(kpFinitePlaceArithmeticPairing hζ v)⁻¹`.
- `kpFinitePlace_steinbergKPCocycle_diagonal`: if `H` is the arithmetic pairing of \(K_v\) or
  its inverse and `ψ` sends the torus defects to `H⁻¹`, then the cover
  `steinbergKPCocycle hc ψ n _ _ H c` restricted to the diagonal torus is `torusPairing H c`. It
  follows from `steinbergKPCocycle_diagonal` and the skew-symmetry `kpHilbertPairing_skew` of the
  Hilbert symbol.
- `kpFinitePlaceWhittakerRankSatisfies_of_inputs` (from `h35` and `hLoc`): at a finite place `w`
  with \(|n|_w = 1\), the Whittaker rank of every realization of the local component of an
  exceptional quasicharacter satisfies every predicate implied by the conclusion of
  Corollary II.2.6. That conclusion is: positive when \(N > 0\), equal to `1` when \(N = 1\),
  where \(N\) = `kpFreeDotOrbitImageCount (m + 1 + 1) n c`. This is
  `KPFinitePlaceWhittakerRankSatisfies` for that predicate.
- `kpExceptionalWhittakerExistenceAtCover_finitePlaceHilbertPairing_of_inputs` (from all hypotheses
  except `hInv`): the corollary for the covers of \(\mathrm{GL}_{m+2}(K_v)\) built from
  `WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v`.
- `kpExceptionalWhittakerExistenceCompletion_of_inputs` (from all twelve hypotheses):
  `KPExceptionalWhittakerExistenceCompletionStatement`.

## The proof

**The main theorem.** For \(\mathrm{GL}_1\) (`r = 0`) the Library's
`kpExceptionalWhittakerExistenceAtCover_rankZero` applies. For `r = m + 1` there are two cases:

- If `H` is the inverse of the arithmetic pairing, it is
  `WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v` by `kpFinitePlaceHilbertPairing_eq_inv`,
  and the case of that pairing applies.
- If `H` is the arithmetic pairing, the case of that pairing applies to `ψ⁻¹` and `H⁻¹`. `hInv`
  then carries the conclusion back to `ψ` and `H`.

**Tame places.** `kpFinitePlaceWhittakerRankSatisfies_of_inputs` computes the torus defects of
the local kernel character with `WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect` and the
diagonal formula with `kpFinitePlace_steinbergKPCocycle_diagonal`. It applies Theorem I.3.5
through `kpExceptionalWhittakerExistence_of_dimensionStatement` (with
`kpFinitePlace_residueNormalizedAbsoluteValue_natCast_of_adicAbv_eq_one` for \(|n|_w = 1\)). `hLoc` provides that
the local central character is exceptional.

**The case of the Weil pairing**, following the proof of Corollary II.2.6:

1. Fix a Haar measure on the adeles of covolume one (`exists_isCovolumeOneAdeleHaar`).
2. `hKer` writes `ψ` as `kpFinitePlaceKernelCharacter hζ v ρ` for a family `ρ` with the global
   defect condition. The kernels are central at all places by `TypeAKernel.ker_le_center`. The
   cover is then definitionally `WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ`.
3. Write the faithful coefficient character as `kpFinitePlaceCoefficientCharacter hζ v ε' hε'`,
   with \(\varepsilon'\) the composite of \(\varepsilon\) and
   `kpFinitePlaceCoefficientEquiv hζ v`.
4. `hStr` gives levels, splittings and topologies whose topology at `v` is that of the given local
   splitting data. The adele quotient is compact (`compactSpace_adeleQuotient`), and the torus
   quotient projection is injective (`typeATorusQuotientProjection_injective`).
5. `hGlob` gives an exceptional quasicharacter \(\omega\) with real exponent whose component at
   `v` is the central character of the given inducing datum.
6. For `i < j`, `kpWeil_exists_isKPRootPowerHeckeCharacter` gives Hecke characters
   \(\chi_{ij}\) with `IsKPRootPowerHeckeCharacter`, and `hΛ` gives their completed L-functions.
7. `hCont` gives the continued Eisenstein series. `hRes` gives the residues \(\theta\) and
   smooth metaplectic automorphy of their values. The proof uses
   `mem_kpArchimedeanFiniteEisensteinSections` to identify membership in the submodule used
   for isotypy and Whittaker criteria with the two conditions on sections used for
   continuation and residues.
8. `h25` gives parts (a) and (b) of Theorem II.2.5. Their hypotheses at the places `w` with
   \(|n|_w = 1\) are supplied by `kpFinitePlaceWhittakerRankSatisfies_of_inputs`.
9. If \(N > 0\), part (a) gives, for every nontrivial character of \(\mathbb{A}_K/K\), a residue
   whose Whittaker coefficient is not identically zero. `hWh` is applied to the span of the
   residues, which consists of smooth metaplectic forms, with `h21` providing isotypy at `v`. This
   gives nonzero Whittaker functionals at `v`.
10. If \(N = 1\), part (b) gives the one-dimensionality at `v`.

When a hypothesis is applied to the given data at `v`, the types of the bound variables agree
only up to proof terms. These steps use `with_reducible exact`, which checks the agreement
argument by argument.
