# Proof of the graded nilpotent raising statement

The module `Langlands.Endoscopy.Weighted.GradedNilpotentRaisingProof` proves
`GradedNilpotentRaisingStatement` of the module
`Langlands.Endoscopy.Weighted.GradedNilpotentRaising` as the theorem
`Langlands.Endoscopy.Weighted.GradedNilpotent.gradedNilpotentRaising`. The axioms used are
`propext`, `Classical.choice` and `Quot.sound`.

## The statement

Let `k` be a finite field of characteristic `p`, `G` a connected reductive group over `k` of
absolute rank at most `N` with `WaldspurgerGood N p`, `a` an action of `μ_m` on `G` with `m` prime
to `p`, `j : C ⟶ G` a closed subgroup representing the fixed points of `a`, `G₀` the identity
component of `C` and `s : S ⟶ G₀` a maximal split torus. For every `X` in the grade `r` that some
cocharacter of `G` contracts there are `g ∈ G₀(k)` and a cocharacter `μ` of `S` such that, for
`ν = μ ≫ s ≫ (G₀ ⟶ G)` and `Y = Ad(g) X`, `Y` has `ν`-weight `2`, and every `Z` in the grade `r`
with `ν`-weights at least `3` satisfies `Ad(h) Y = Y + Z` for some `h ∈ G₀(k)`.

## The proof

The proof is the single term

`raising_of_associated gradedAssociatedCocharacter`.

- `gradedAssociatedCocharacter : GradedAssociatedCocharacterStatement` (module
  `Langlands.Endoscopy.Weighted.GradedAssociatedCocharacterProof`) gives, for `X` as above, a
  cocharacter `χ` of `G₀` for which `X` has weight `2` after composing with `G₀ ⟶ G`, and such
  that for every `i ≥ 1` the bracket with `X` maps the `χ`-weight space of weight `i` of
  `Lie(G₀)` onto the vectors of weight `i + 2` in the grade `r`.
- `raising_of_associated : GradedAssociatedCocharacterStatement → GradedNilpotentRaisingStatement`
  (module `Langlands.Endoscopy.Weighted.GradedNilpotentTransport`) turns this cocharacter into the
  conclusion. With the grade stability and grading lemmas `grade_stable` and `grade_graded` of the
  module `Langlands.Endoscopy.Weighted.GradeWeightStability`, the triangular orbit criterion
  `RationalLie.triangularOrbit_of_graded` raises `X` by every vector of the grade of weights at
  least `3` for `χ`. Conjugacy of maximal split tori in `G₀`
  (`smoothMaximalSplitTorusConjugacy`, through `exists_innerIso_comp_eq_cocharacter`) gives
  `g ∈ G₀(k)` moving `χ` into the prescribed torus `S` as a cocharacter `μ`. The proof then
  transports the weight conditions and the raising along `Ad(g)`.

The pages [GradedNilpotentTransport.md](GradedNilpotentTransport.md) and
[GradeWeightStability.md](GradeWeightStability.md) describe these two modules.

## Relation to the source

The statement is the residue-field input of Waldspurger, *Endoscopie et changement de
caractéristique* (source `waldspurger-endoscopie-changement-caracteristique-preprint`),
Lemmes 2.9.1, 2.9.2 and 2.10.2, pp. 26–28. On p. 28 Waldspurger integrates the graded
`sl₂`-triple to a homomorphism from `SL₂` to the ambient group `G_d`. The image of the
diagonal torus lies in the grade-zero group `G_{d,v}`. Restriction to this torus in `SL₂`
gives the cocharacter. On p. 27 surjectivity of the bracket with `X` follows from the
representation theory of `sl₂` and projection to the grade of `X`.

The Lean proof obtains both the cocharacter and bracket surjectivity from
`gradedAssociatedCocharacter`, as explained in
[GradedAssociatedCocharacterProof.md](GradedAssociatedCocharacterProof.md).
