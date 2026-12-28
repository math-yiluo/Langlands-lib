# Adelic actions from local models

`AdelicModelsStatement` addresses the representation spaces in the
restricted products of Arthur, §1.5, Theorem 1.5.2 and (1.5.3)–(1.5.5),
and Mok, §2.5, Theorem 2.5.2 and (2.5.1)–(2.5.8). It combines the
completion of smooth factors with the analytic construction on the
symmetric Hecke module.

A `SmoothModel` is a nonzero complex representation with admissibility
and unitarizability. `LocalModels` assigns such a model to each occurrence
at a finite place, and a `LocalAction` with compact admissibility at each
infinite place. Outside an initial finite set $S_0$ of finite places, the
smooth space fixed by the prescribed open subgroup must have dimension one
for distinguished occurrences and be zero for the others.

Assume an affine locally finite type Hecke stage over a number field,
ordinary discrete data `HeckeDiscrete X` and compact-set coverage. The
statement also assumes the structural results listed in its initial
implications, including `SmoothFactorsStatement`, `SliceActionStatement`
and `SliceOperatorsStatement` and their inputs. For the assigned local
models of paired packets it gives one family of `AdmissibleFactors`
satisfying `LocalModels.Completes`. This keeps the given archimedean
actions and embeds each smooth finite-place representation densely,
injectively and equivariantly. All open-subgroup fixed spaces are
preserved and all Schwartz–Bruhat operator traces agree with the given
smooth characters for the same Haar measure.

For each symmetry and slice family at $S_0$ there is then a choice of
`TestAction` for every restricted occurrence satisfying `Realizes`. The
choice can depend on the slice family. It uses the same local factors
for all its levels. This is the action field needed for an occurrence
model before imposing a component character or taking copies. Assigning
the local models to the correct packet labels, proving their unitarity
and identifying their spectral contributions are separate inputs.
