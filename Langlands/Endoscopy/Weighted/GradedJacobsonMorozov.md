# Graded Jacobson–Morozov over a finite field

`Langlands.Endoscopy.Weighted.GradedJacobsonMorozov` states the bracket part of
Waldspurger's Lemme 2.9.1 for nonzero elements in a tame grading. The module
contains no proof.

## Statement

Let `k` be a finite field of characteristic `p` and `G` a connected reductive
`k`-group. Assume `WaldspurgerGood N p` and
`splitRank ((GroupScheme.baseChange (toAlgebraicClosure k)).obj G) ≤ N`,
so the absolute rank is at most `N`. Let `m` be positive with `(m : k) ≠ 0`
and let `a` be an action of `μ_m` on `G` by automorphisms over `k`. The
subspace `grade a r` of `Lie(G)(k)` is the weight space for the character
`ζ ↦ ζ^r` of `μ_m`, with `r ∈ ℤ/m`.

`GradedNilpotent.GradedJacobsonMorozovStatement` takes `X ≠ 0` in `grade a r`
with `X ∈ Geometry.Building.cocharacterPositiveLie ν` for some `k`-cocharacter
`ν` of `G`. This means that only strictly positive weights occur in `X` for `ν`.
It asserts the existence of `H ∈ grade a 0` and `Y ∈ grade a (-r)` satisfying
Mathlib's `IsSl2Triple H X Y`. In the Lie algebra `Additive (lieKernel G k)`
with the bracket from `Langlands.GroupScheme.Lie.FieldAlgebraLie`, this means

* `H ≠ 0`,
* `⁅X, Y⁆ = H`,
* `⁅H, X⁆ = 2 • X`, and
* `⁅H, Y⁆ = -(2 • Y)`.

## Relation to the source

See Waldspurger, *Endoscopie et changement de caractéristique*, §1.1, p. 6,
and §2.9, formulas (1) and (2) and Lemme 2.9.1, p. 26
(`waldspurger-endoscopie-changement-caracteristique-preprint`, SHA-256
`17e707c396eeab61417f72e2b936ec7ab91a572c03284937c11a558c759d695b`).
The prime condition is `(P_N)`. Waldspurger grades by characters of tame
inertia. The formulation here keeps an arbitrary action of `μ_m` and the
rational contraction condition from `GradedNilpotentRaising`. In a grading
factoring through `μ_m`, the character indexed by `r` corresponds to the
fraction `r/m` modulo `ℤ` in (1). The bracket adds grades as in (2).

Waldspurger starts with an ungraded triple `(X, H₁, Y₁)`. Taking the grade-zero
component `H` of `H₁` and the grade-`−r` component `Y₂` of `Y₁` gives
`[H,X] = 2X` and `[X,Y₂] = H`. The proof on p. 26 then invokes a correction
of `Y₂` preserving the latter equation and imposing `[H,Y₃] = −2Y₃`.
Taking the grade-`−r` component of `Y₃` preserves both equations because
`X` has grade `r` and `H` has grade zero.

The source also specifies that `Y` is nilpotent and `H` semisimple.
The Lean proposition asks only for the displayed relations. Mathlib places
`H` first and requires it to be nonzero. For `X ≠ 0` and `p ≠ 2`, the equation
`[H,X] = 2X` forces this. At `X = 0`, the equation `[X,Y] = H` would force
`H = 0`. The separate lemma `grade_bracket_for_zero` in
`GradedSl2Surjectivity` handles that case of the associated cocharacter
problem with the trivial cocharacter.
