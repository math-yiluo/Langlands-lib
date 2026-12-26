# Proof of stable localization and central translation

`stableLocalizationLaws` proves `StableLocalizationLaws` of the module
`StableLocalizationStatement`. That statement collects the support
reduction and the use of central translates in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, III.7.6(ii),
p. 406. The proof checks the four assertions from the definitions of the
modules `StableLocalization`, `SourceStability`, `Localization`,
`FiniteOrbits`, `SemisimpleSupport` and `CentralTranslation`. It does not
follow an argument of the source.

## Stable rows as sums of ordinary rows

Two private lemmas describe the stable rows of a `StableSource` `R`.

* `sum_row`: the stable row at a regular point `p` is the sum of the
  ordinary evaluations `M.tests.eval r` over the representatives
  `(R.classes p).reps`. This expands the linear combination of unit
  coefficients `sourceRows`.
* `same_sum`: for any other transversal `T : StableRepresentatives M.α p`,
  the sum of the orbital integrals of a Schwartz–Bruhat function over
  `(R.classes p).reps` equals the sum over `T.reps`. Each representative
  `t` is rationally conjugate to a unique element `r t` of `T`. Uniqueness
  in the two transversals makes `t ↦ r t` a bijection. Since the measures
  of `R` are coherent and the character of `R` is trivial,
  `Source.index_normalized_conj`, applied with the theorem
  `orbitalCharacter`, gives equal orbital integrals at `t` and at `r t`.

## Clopen localization preserves stability

Let `D` be a `StableClassParameter` and let `V` be a clopen subset of its
parameter space. Write `P` for the clopen tests `sourceTests M.d D.P`.

* `cut_row`: the stable row at `p` of the projection of a test to `V` is
  the stable row of the test if `D.P.value p ∈ V`, and `0` otherwise.
  Regular points are semisimple, and the representatives of `p` are
  geometrically conjugate to `p`. The field `classes` of `D` therefore
  gives every representative the parameter of `p`. By `eval_project`, the
  projection either keeps every summand of `sum_row` or kills every one.
* `localize` proves the first assertion. Membership in `sourceGeom` is
  kept with the same finite-orbit set `O`: the cut function is the
  indicator of the preimage of `V` times the original function, so it
  vanishes wherever the original function does. For stability, `cut_row`
  shows that the projection maps `stableKernel` into itself. Hence its
  transpose, which is `D.localize`, maps the annihilator `stableDual` into
  itself.

## Decomposition over semisimple fibres

The private lemma `split_support` holds for any clopen tests `P` with a
zero-dimensional Hausdorff parameter space and any submodule `H` of
distributions preserved by the transposes of all clopen projections. It
states that `H ⊓ P.supported S` lies in `⨆ c, H ⊓ P.supported {c}` for
every finite `S`. The proof inducts on `S`; for `S = ∅` the support is
zero by `supported_empty`. To add a value `c ∉ S`, choose a clopen
neighbourhood `V` of `c` disjoint from `S`. This uses
`exists_isClopen_mem_of_isOpen`, since `Sᶜ` is open. Let `v` be the
transpose of the projection to `V` applied to `δ`. Then `v` is supported
at `c`, and `δ - v` is supported on `S`. Both claims are checked on raw
functions through `cut_fn`. Both pieces lie in `H`, so the induction
hypothesis applies to `δ - v`.

`decompose` proves the second assertion. Given `δ` in `stableSourceGeom`,
`sourceGeom_support` gives a finite set `S` of parameter values with `δ`
supported over `S`. By `localize`, `split_support` applies with
`H = stableSourceGeom M R`. For each `c`, `supported_eq_onSet` rewrites
support at `{c}` as support on the preimage of `{c}` under the parameter.
`JordanParameter.preimage` identifies this preimage with
`overSemisimple M.α (D.fibre c)`, because a semisimple point lies in the
fibre exactly when its parameter is `c`. A summand of the decomposition is
therefore geometric, stable and supported over the fibre, that is, it lies
in `stableSourceOver M R (D.fibre c)`. Conversely, each
`stableSourceOver M R (D.fibre c)` lies in `stableSourceGeom M R`, since
`sourceOver` is contained in `sourceGeom`.

## Central translation

`translate_row` proves the third assertion. Lift the invariant test to a
Schwartz–Bruhat function `b` and expand both stable rows by `sum_row`.
Translating the representatives of `p` by `z` gives a transversal of the
class of `z p`: this is the private construction `shiftReps` of the module
`StableSeparation`, and `CentralTranslation.regular` is defined from the
same translation. By `same_sum`, the stable row at `z p` may be computed
with these translated representatives. After reindexing by `Finset.sum_map`,
each summand is the identity `CentralTranslation.source_orbital` under the
hypothesis `CentralTranslation.Measures M z`.

For the fourth assertion, `CentralTranslation.source_mem` moves the support
condition of `sourceOver M O` to `sourceOver M (move z O)`. If a test lies
in `stableKernel`, then `translate_row` shows that its pullback lies in
`stableKernel` as well. So the transpose of `CentralTranslation.invariantMap`
preserves `stableDual`.
