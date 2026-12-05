# Evaluation on algebraic section rings at complex points

The structural map to `Spec ℂ` makes `Γ(X, U)` a complex algebra for every
algebraic open `U` of a complex scheme `X`. The abbreviation
`complexSectionAlgebra` uses this map on sections and the canonical
identification `Γ(Spec ℂ, ⊤) ≅ ℂ`. The algebra structure is supplied locally
where it is used.

The map `complexSectionEvaluate` pulls a section back along the complex point
viewed as a morphism `Spec ℂ ⟶ X`. It agrees with the local value computed
through the stalk, by `pointEval_germ_eq_appLE`. The lemma
`complexZariskiOpen_mem_map` describes the preimage of a Zariski open on
complex points.

For affine `U`, `complexSectionEvaluate_bijective` identifies the complex
points in `U` with the complex algebra characters of `Γ(X, U)`. A point
lying in `U` factors through the open immersion `Spec Γ(X, U) ⟶ X`.
Full faithfulness of `Spec` then gives its unique character. Conversely a
complex algebra character gives a morphism from `Spec ℂ` into this affine
open, and its compatibility with scalars gives a point over `Spec ℂ`.

This comparison is derived from the affine scheme correspondence and the
section maps for morphisms of schemes, using `IsAffineOpen.fromSpec` and
`Scheme.ΓSpecIso`. The comparison with local values uses the existing
stalk evaluation in `SmoothSchemeLocalValues`.
