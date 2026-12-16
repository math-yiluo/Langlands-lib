# Presentations of closed subfunctors: proof

This module proves `Langlands.IndSchemePresentation.ClosedSubfunctorStatement` as the
theorem `Langlands.IndSchemePresentation.closedSubfunctorStatement`. The auxiliary
constructions live in the namespace `Langlands.IndSchemePresentation.ClosedSubfunctor`.

## Statement proved

Let `α : F' ⟶ F` be a closed immersion on affine tests between functors on commutative
`k`-algebras (`IsClosedImmersionOnAffines`), and let `P` be a sequential presentation of
`F` with stages `X_n`. Then `F'` has a sequential presentation `P'` with closed immersions
`ι_n : P'.X n → X_n` over `Spec k`, such that `α` applied to the point of `F'` given by a
point `y` of `P'.X n` equals the point of `F` given by `y ≫ ι_n`. If the stages of `P` are
projective, so are those of `P'`; if they are locally of finite type and quasi-compact, so
are those of `P'`.

## Proof

**The ideal of a point.** A point `x ∈ F(A)` satisfies `ClosedAt α x` when some ideal `I` of
`A` has the property that the image of `x` under a map `f : A → B` comes from `F'` exactly
when `f` kills `I`. A closed immersion on affine tests is exactly one for which every point
satisfies `ClosedAt`. For such `x`, `idealOf hx` is a chosen ideal. The ideal is unique
(`eq_idealOf`, tested on `A → A / J`), hence compatible with base change:
`idealOf (F(f) x) = (idealOf x)·B` for `f : A → B` (`idealOf_map`). Moreover `x` comes
from `F'(A)` exactly when `idealOf x = 0` (`mem_range_iff`). An ideal is zero once it
becomes zero after inverting each element of a family generating the unit ideal
(`eq_bot_of_map_away`).

**Schemes with points in `F`.** The construction is carried out for a `SchemePoints F`: a
scheme `Y` over `k` with a map `pts` from its points over `k` to `F`, natural in the test
algebra. It assumes `IsClosed α`, i.e. `ClosedAt` holds for every point of `Y`. The
`n`-th stage of `P` with `P.points n` is such a scheme (`ofStage`), and it satisfies
`IsClosed` when `α` is a closed immersion on affine tests (`isClosed_ofStage`).

**The ideal sheaf.** For an affine open `U` of `Y`, the sections `Γ(Y, U)` form a
`k`-algebra (`sectAlg`) and the open immersion `Spec Γ(Y, U) → Y` is a point of `Y`
(`chart`). The ideal sheaf `idealSheaf S hS` assigns to `U` the ideal of the point of `F`
given by this chart. It is compatible with basic opens by `idealOf_map` and the
naturality of `pts`, since restricting the chart of `U` to `D(f)` gives the chart of
`D(f)` (`resAlg_chart`).

**Points of `Y` that come from `F'`** (`mem_range_iff_le_ker`). For every point
`t : Spec C → Y` over `Spec k`, the point `pts C t` of `F` comes from `F'` exactly when the
ideal sheaf is contained in the kernel `t.ker` of `t`.

- If `t` lands in an affine open `U`, then `t` is `Spec` of a `k`-algebra map
  `Γ(Y, U) → C` (`localAlg`, `localAlg_chart`). So the ideal of `pts C t` is the image of
  the ideal sheaf on `U` (`idealOf_points_eq_map`). This image is zero exactly when the
  map kills the ideal sheaf on `U`, which happens exactly when `t` factors through the
  closed subscheme, i.e. when the ideal sheaf is contained in `t.ker` (`le_ker_of_le`,
  `le_ker_localHom`; `mem_range_iff_le_ker_of_le`).
- In general, cover `Spec C` by basic opens `D(b_p)`, one around each prime `p`, each
  mapped by `t` into an affine open of `Y`. The elements `b_p` generate the unit ideal of
  `C`. The ideal of `pts C t` is zero exactly when its images in all the localisations
  `C[1/b_p]` are zero. By the affine case applied to the restrictions of `t`, this happens
  exactly when the ideal sheaf is contained in the kernels of all the restrictions. That
  is equivalent to containment in `t.ker`: one direction is `Scheme.Hom.le_ker_comp`, and
  the other checks containment in the kernel on the open cover
  `Scheme.affineOpenCoverOfSpanRangeEqTop` (`le_ker_of_openCover`).

A morphism `f : Y' → Y` over `k` such that `pts (y ≫ f)` comes from `F'` for every point
`y` of `Y'` has the ideal sheaf in its kernel (`le_ker_of_points`). The proof checks this
on the affine open cover of `Y'`, making each piece `Spec R` a point over `k`.

**The closed part.** `closedPart S hS` is the closed subscheme of `Y` cut out by the ideal
sheaf, over `Spec k` through `Y`, and `closedPartι S hS` is its inclusion, a closed
immersion.

- For a point `y` of the closed part, `pts (y ≫ closedPartι)` comes from `F'`: the ideal
  sheaf is the kernel of the inclusion (`ker_subschemeι`), so it lies in the kernel of
  `y ≫ closedPartι` (`points_closedPartι_mem`). The point `closedPoints S hS A y` of `F'`
  is a chosen preimage under `α`, so `α (closedPoints y) = pts (y ≫ closedPartι)`
  (`app_closedPoints`).
- A morphism to `Y` whose kernel contains the ideal sheaf factors through the closed part
  (`liftClosedPart`, from `IsClosedImmersion.lift`).
- `closedPoints` is injective when `α` and `pts` are, because the closed immersion
  `closedPartι` is a monomorphism (`closedPoints_injective`). It is natural when `α` is
  injective (`closedPoints_natural`).

**The presentation** (`presentation`). The `n`-th stage is the closed part `stage h P n`
of the `n`-th stage of `P`, with inclusion `stageι h P n`. Points are given by
`closedPoints`; `app_closedPoints` is the compatibility of `α` with the inclusions that
the statement requires.

- **Transitions.** `stageStep h P n` is the factorisation of `stageι_n ≫ P.step n`
  through the `(n+1)`-st closed part. The kernel condition holds by `le_ker_of_points`,
  since `points_closedPartι_mem` and the compatibility of `P` give it on points. The
  transition is a closed immersion because its composite with the closed immersion
  `stageι_{n+1}` is the closed immersion `stageι_n ≫ P.step n`
  (`IsClosedImmersion.of_comp_isClosedImmersion`).
- **Axioms.** Injectivity and naturality come from `closedPoints_injective` and
  `closedPoints_natural`. Compatibility follows from that of `P` and the injectivity of
  `α`. For exhaustion (`exhaustive_closedPoints`), an element `x` of `F'(A)` has
  `α x = P.points n A t` for some point `t` of some `X_n`. By `mem_range_iff_le_ker` the
  point `t` factors through the closed part, and the factorisation maps to `x`.
- **Projectivity and finite type.** A closed immersion followed by an H-projective
  morphism is H-projective (`isProjectiveMorphism_comp`). Closed immersions are locally
  of finite type and quasi-compact, and both properties are stable under composition.

## Provenance

The construction is the standard one: a closed sub-ind-scheme of an ind-scheme presented
as an increasing union of closed subschemes is presented by the closed subschemes of the
stages that represent its pullbacks. It has no separate literature source.
