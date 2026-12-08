# Finite length of Harris automorphic forms at fixed level and infinitesimal character

Lean module: `Langlands.Shimura.PEL.HarrisAutomorphicCharacterFiniteLengthProof`.

## Statement

The theorem

```
theorem harrisAutomorphicCharacterFiniteLength :
    HarrisAutomorphicCharacterFiniteLengthStatement D C
```

in the namespace `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel` proves the proposition
`HarrisAutomorphicCharacterFiniteLengthStatement D C` of the module
`Langlands.Shimura.PEL.HarrisCMAutomorphicMatsushimaHeckeInputs`, for every datum
`D : CentralSimpleUnitaryData E F A n` with `E F A : Type` and every family of signature charts
`C` (general `Φ`), with no further hypotheses.

The proposition says: if `A` is a division algebra, `χ₀` is a character of the positive real
scalars, `J` is a compact open subgroup of \(GG(\mathbb A_f)\) and `c` is a function on the centre
of \(U(\mathfrak g_{\mathbb C})\), then every independent family `M : ι → Submodule ℂ
(D.automorphicForms C)` of nonzero subspaces, each contained in \(\mathcal A_{\chi_0}\), stable
under \(K_\infty\) and \(\mathfrak g_{\mathbb C}\), and consisting of \(J\)-fixed forms on which
every central `z` acts by the scalar `c z`, has a finite index type `ι`.

## Proof

The proof is a single application of the reduction
`harrisAutomorphicCharacterFiniteLength_of_levelAdmissible D C` (module
`Langlands.Shimura.PEL.HarrisAutomorphicCharacterFiniteLengthReduction`), whose type is
`HarrisAutomorphicCharacterFiniteLengthReductionStatement D C`:

```
HarrisAutomorphicLevelAdmissibleStatement D C →
  KottwitzReal.HarrisGKFinitenessStatement.{0, 0, 0, 0} D C →
    HarrisAutomorphicCharacterFiniteLengthStatement D C
```

to its two premises, both proved in the Library:

- `harrisAutomorphicLevelAdmissible D C` (module
  `Langlands.Shimura.PEL.HarrisAutomorphicLevelAdmissibleProof`) proves
  `HarrisAutomorphicLevelAdmissibleStatement D C`: for a division algebra, every subspace of
  \(\mathcal A_{\chi_0}\) of \(J\)-fixed forms on which the centre of
  \(U(\mathfrak g_{\mathbb C})\) acts through `c` is admissible for \(K_\infty\). This is
  Harish-Chandra's finiteness theorem for automorphic forms (Borel–Jacquet, *Automorphic forms
  and automorphic representations*, Proc. Sympos. Pure Math. 33, part 1 (1979), §4.3(i),
  p. 195).
- `KottwitzReal.harrisGKFiniteness D C` (module `Langlands.Shimura.PEL.HarrisGKFinitenessProof`)
  proves `KottwitzReal.HarrisGKFinitenessStatement D C` in all universes; here it is used at the
  universe level `0` of the automorphic forms. It says that for every `c`, finitely many
  irreducible admissible \((\mathfrak g_{\mathbb C},K_\infty)\)-modules represent every
  irreducible admissible one on which each central `z` acts by `c z` (Harish-Chandra's
  finiteness theorem).

The reduction itself applies the abstract result
`Langlands.Archimedean.finite_of_iSupIndep_of_isAdmissible` (module
`Langlands.Representation.Archimedean.GKModuleIndependentFamilyFinite`) to the subspace of
\(J\)-fixed forms of \(\mathcal A_{\chi_0}\) with infinitesimal character `c`: an independent
family of nonzero \((\mathfrak g, K)\)-submodules of an admissible module with an infinitesimal
character, when there are only finitely many irreducible isomorphism classes with that
infinitesimal character, is finite. Its Markdown page describes that argument.

The theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
