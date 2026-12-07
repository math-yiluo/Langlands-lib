# Finite length of Harris automorphic forms from admissibility and Harish-Chandra finiteness

Lean module: `Langlands.Shimura.PEL.HarrisAutomorphicCharacterFiniteLengthReduction`.

This module states and proves a conditional reduction, in the namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`:

```
HarrisAutomorphicLevelAdmissibleStatement D C →
  KottwitzReal.HarrisGKFinitenessStatement.{0, 0, 0, 0} D C →
    HarrisAutomorphicCharacterFiniteLengthStatement D C
```

The proposition is `HarrisAutomorphicCharacterFiniteLengthReductionStatement D C`; its proof is
`harrisAutomorphicCharacterFiniteLength_of_levelAdmissible D C`. Here `E F A : Type` and `Φ` is
general, as in the conclusion. Both antecedents remain explicit premises; neither is proved
here, so the module supplies no unconditional proof of
`HarrisAutomorphicCharacterFiniteLengthStatement` (of
`Langlands.Shimura.PEL.HarrisCMAutomorphicMatsushimaHeckeInputs`).

- `HarrisAutomorphicLevelAdmissibleStatement` (module
  `Langlands.Shimura.PEL.HarrisAutomorphicLevelAdmissible`): for a division algebra, every
  subspace of \(\mathcal A_{\chi_0}\) of \(J\)-fixed forms on which the centre of
  \(U(\mathfrak g_{\mathbb C})\) acts through \(c\) is admissible for \(K_\infty\)
  (Borel–Jacquet 1979, §4.3(i)).
- `KottwitzReal.HarrisGKFinitenessStatement` (module
  `Langlands.Shimura.PEL.HarrisDiscreteSeriesFinitenessReduction`), at the universe of the
  automorphic forms: for every \(c\), finitely many irreducible admissible
  \((\mathfrak g_{\mathbb C},K_\infty)\)-modules represent every irreducible admissible one on
  which each central \(z\) acts by \(c(z)\) (Harish-Chandra; Wallach, *Real reductive groups I*,
  Theorem 5.5.6).

## Implemented proof

Fix the data of the conclusion: `hdiv`, \(\chi_0\), \(J\), \(c\) and an independent family
\(M_i\) of nonzero subspaces of \(\mathcal A_{\chi_0}\), stable under \(K_\infty\) and
\(\mathfrak g_{\mathbb C}\), of \(J\)-fixed forms on which each central \(z\) acts by \(c(z)\).

Let \(W\) be the subspace of forms \(\varphi\in\mathcal A_{\chi_0}\) fixed by \(J\) with
\(z\varphi=c(z)\varphi\) for every central \(z\). The first premise makes \(W\) admissible, and
every \(M_i\) lies in \(W\).

The proof applies `Langlands.Archimedean.finite_of_iSupIndep_of_isAdmissible` (module
`Langlands.Representation.Archimedean.GKModuleIndependentFamilyFinite`) to the pair
`D.archimedeanPair C`, the actions `D.automorphicKAction C` and `D.automorphicLie C`, the
subspace \(W\) and the function \(c\). Its remaining hypotheses are supplied as follows.

- Stable subspaces of the automorphic forms are \((\mathfrak g_{\mathbb C},K_\infty)\)-modules:
  `CentralSimpleUnitaryData.isGKModule_restrict`.
- Harish-Chandra finiteness: the second premise at the function \(c\).
- The splitting of \(K_\infty\) into a compact group and scalars on \(W\): the compact group is
  \(K_c=\)`KottwitzReal.harrisCompactFactor D C`, compact by `compactSpace_harrisCompactFactor`
  (its topological group structure needs `Module.Finite ℚ A`, from `D.finite_rat`), mapped into
  \(K_\infty\) by the inclusion `Subgroup.inclusion inf_le_left`, which is continuous. For
  \(k\in K_\infty\) let \(r\) be the positive real scalar `scale` of \(k\) and \(k_0\) its
  normalization `normalized`, which lies in \(K_c\) (`normalized_mem_harrisCompactFactor`). Then
  \(k=r\,k_0\) (`scalarPoint_mul_normalized`) and \(r\) is central
  (`positiveRealScalarStabilizer_commute`), so \(k=k_0\,r\). On \(W\subseteq\mathcal A_{\chi_0}\)
  the scalar \(r\) acts by \(\chi_0(r)\), hence \(k\) acts on \(W\) as \(\chi_0(r)\) times
  \(k_0\).
- Each \(M_i\) is contained in \(W\), stable, and has infinitesimal character \(c\): these are
  hypotheses of the conclusion.

The abstract theorem then gives `Finite ι`.
