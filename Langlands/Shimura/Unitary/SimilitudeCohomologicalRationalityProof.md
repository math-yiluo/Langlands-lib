# Proof of rationality of cohomological finite parts of the Harris similitude group

`similitudeCohomologicalRationality` proves `SimilitudeCohomologicalRationalityStatement D C`
for every central simple unitary datum `D` and every Harris signature chart `C`, in every rank,
with no further hypotheses. The statement is in the module
`SimilitudeCohomologicalRationalityStatement`: for division data, a cohomological automorphic
representation `π_∞ ⊗ π_f` of the similitude group `GG` with nonzero relative cohomology
`H^i(𝔤, K_∞; π_∞ ⊗ ξ)`, where `ξ = ℂ ⊗_{K₀,j₀} W` comes from an absolutely irreducible
algebraic representation `ρ₀` over a number field `K₀`, the finite part `π_f` has a model `π_K`
over a number field `K` containing `K₀`, compatibly with the embeddings `j : K → ℂ` and
`j₀ : K₀ → ℂ`.

## Route

The proof follows Clozel's argument (L. Clozel, *Motifs et formes automorphes: applications du
principe de fonctorialité*, 1990, Proposition 3.16, attributed there to Drinfeld and Manin): the
fixed vectors of `π_f` at one level carry a rational structure for the Hecke operators, and an
irreducible representation is determined by its Hecke module at a level where it has nonzero
fixed vectors. The module combines two results of the Library.

1. `similitudeCohomologicalHeckeRationality` (module
   `SimilitudeCohomologicalHeckeRationalityProof`) proves
   `SimilitudeCohomologicalHeckeRationalityStatement D C`: under the hypotheses of the target,
   for every compact open level `U` of `GG(𝔸_f)` there are a finite-dimensional `K₀`-vector space
   `M`, `K₀`-linear operators `T_g` on `M` and an injective complex linear map
   `π_f^U → ℂ ⊗_{K₀} M` carrying the double-coset operator `[U g U]` to the scalar extension of
   `T_g`.
2. `LevelHecke.numberFieldModelOfHeckeEmbedding` (module `LevelHeckeNumberFieldModel`) proves
   `LevelHecke.NumberFieldModelOfHeckeEmbeddingStatement`: a smooth irreducible complex
   representation `π` of a topological group with nonzero fixed vectors at a compact open level
   `U`, whose fixed vectors embed Hecke-equivariantly into `ℂ ⊗_{K₀} M` as above, has a model
   over a number field `K` with `ι' : K₀ → K` and `j : K → ℂ` such that `j ∘ ι' = j₀`.

The conclusion of the second result is the conclusion of the target, with `ι = ι'`.

## Implementation

The module contains three theorems.

* `exists_compactOpenLevel_fixedVectors_ne_bot`: a nonzero smooth complex representation of
  `GG(𝔸_f) = D.rationalInvolution.FiniteAdelicPoints` has nonzero fixed vectors under some
  compact open subgroup. A nonzero vector `v` is fixed by an open subgroup (smoothness), which
  contains a compact open subgroup `H`
  (`exists_compact_openSubgroup_subset_points`, using that the finite adeles of `ℚ` are
  Hausdorff, locally compact and totally disconnected); `v` is a nonzero vector fixed by `H`.
* `similitudeCohomologicalRationality_of_hecke`: `SimilitudeCohomologicalHeckeRationalityStatement
  D C` implies `SimilitudeCohomologicalRationalityStatement D C`. The proof introduces the
  hypotheses of the target and applies the Hecke statement to them. Since `π_f` is irreducible,
  its space is a simple module over the group algebra and hence nonzero; admissibility gives
  smoothness, its first component, so the previous theorem gives a level `U` with
  `π_f^U ≠ 0`. With the complex structure `j₀.toAlgebra` on `K₀` fixed, as in both statements,
  the Hecke statement at `U` gives `M`, `T` and the embedding, and
  `numberFieldModelOfHeckeEmbedding` gives the model. The instance `Module.Finite ℚ A`
  (`finite_rat`), which holds for every datum, is fixed for the modules used.
* `similitudeCohomologicalRationality`: the previous theorem applied to
  `similitudeCohomologicalHeckeRationality`.
