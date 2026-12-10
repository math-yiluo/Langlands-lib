# Smooth torus sections lie in fixed-level spaces

The smooth statements of
`Langlands.Covering.CentralCoverSmoothEisensteinStatements` have two kinds of
section spaces on a finite central covering `π : E → G(𝔸)`:

- `coverSmoothSectionsAtLevel hsmooth hcalc rho π Γ L J`, the smooth
  automorphic functions on `Γ \ E` that are right invariant under one finite
  level `L` and annihilated on every archimedean slice by one ideal `J` of the
  center of the enveloping algebra;
- `coverSmoothTorusSections hsmooth hcalc rho π Γ hK H χ`, the smooth
  automorphic functions induced from a character `χ` of a subgroup `H`, whose
  level and annihilating ideal may vary with the section.

This module shows that every smooth automorphic function, in particular every
smooth torus section, lies in a fixed-level space whose level is contained in
the preimage of a maximal compact subgroup `K` and whose ideal has finite
codimension. Hypotheses of the fixed-level parts of the per-covering
statements of `Langlands.Covering.CentralCoverPerCoveringStatements` can
therefore be applied to one torus section at a time.

## Levels

Here `π` is a finite central covering, `G` is connected reductive and `K` is a
maximal compact subgroup of `G(𝔸)`.

- `exists_stableLevel_of_isCoverSmoothAutomorphicFunctionOn`: a smooth
  automorphic function `φ` on `Γ \ E` lies in
  `coverSmoothSectionsAtLevel hsmooth hcalc rho π Γ L J` for a finite level `L`
  contained in the preimage of `K` and an ideal `J` of finite codimension, and
  `L` can be chosen normalized by every element of `E` whose image in `G(𝔸)`
  has trivial finite component. Smoothness of `φ` gives some finite level `L₀`
  under which `φ` is right invariant, and center-finiteness gives the ideal `J`.
  The theorem `coverSeparatedFiniteLevel` of
  `Langlands.Covering.CentralCoverSeparatedFiniteLevel` shrinks `L₀` to a finite
  level `L ⊆ L₀` inside the preimage of `K` that is normalized by the elements
  of `E` with trivial finite projection; right invariance under `L₀` implies
  right invariance under `L`.
- `exists_level_of_isCoverSmoothAutomorphicFunctionOn`: the same without the
  normalization clause.
- `exists_level_of_mem_coverSmoothTorusSections`: a smooth torus section lies
  in such a fixed-level space, since its first defining clause is that it is a
  smooth automorphic function.

## Singularities

- `CoverSmoothRootHyperplaneSingularitiesFor.of_forall_mem`: the predicate
  `CoverSmoothRootHyperplaneSingularitiesFor r hA hT S original` of the smooth
  statements is a condition on each section of `S` separately. Hence it holds
  for `S` as soon as every `φ ∈ S` belongs to some set `S'` for which it holds.
  With the previous results, root-hyperplane singularities for all
  fixed-level spaces give them for the torus sections.
