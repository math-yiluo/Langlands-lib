# Mackey constituents at a proper intermediate field, from the solutions of smaller problems

Module `Langlands.Global.Arithmetic.HarrisProposition48GeneralMackeyConstituent`, namespace
`Langlands.Global.Harris.Proposition48Problem`. The universe `uF` is for the local fields
of the problems and `uV` for the spectral presentations.

In the induction of Harris 1998, Proposition 4.8, for a problem `Q` over `E` with inducing
field `E'`, normal closure `L` and global character `ξ`, the Mackey constituent of
`b ∈ Gal(L/E)` over an intermediate field `K` of `L/E` is a cuspidal class over `K` that is a
weak automorphic induction of the Mackey character `Q.mackeyCharacter K b` (the character
`b(ξ) ∘ N` of `K · b(E')`). The Library expresses this by `Q.IsMackeyConstituent K b`. The module
produces such a class at every proper intermediate field from the solutions of problems of
smaller induction degree.

## Result

`Proposition48Problem.exists_supercuspidalMackeyConstituent`. Let `Q` satisfy the one-place
exact-stabilizer hypotheses (`IsAuxiliaryExactStabilizerValid`, which includes Harris's
condition (4.12)) and the spacing conditions (`IsSpaced`), and suppose (`ih`) that every
problem of smaller induction degree with the same two properties has a solution with induced
complex-place parameters (`HasParameterSolution.{uF, uV}`). Then for every intermediate field
`K` of `L/E` with `1 < [K : E]` and every `b ∈ Gal(L/E)` there are `r` and a cuspidal
realization `S` of rank `r + 1` over `K` such that

- `S` has unitary central character (`HasUnitaryCentralCharacter`).
- the class of `S` is a Mackey constituent of `b` over `K` (`Q.IsMackeyConstituent K b`).
- the class of `S` is supercuspidal at every finite place of `K` above the auxiliary place
  `Q.Ps.v`, and at every finite place of `K` above its complex conjugate
  `conjPlace Q.E Q.Ps.v`.

## Proof

1. `exists_auxiliaryExactStabilizerMackeyChild_of_one_lt` (module
   `HarrisProposition48GeneralMackeyChild`) gives an auxiliary Mackey child `R` of `Q` at `K`
   and `b` that satisfies the exact-stabilizer hypotheses and has smaller induction degree.
   It is spaced by `IsSpaced.of_auxiliaryMackeyChild`.
2. `proposition48AuxiliaryParityNormalization` gives a Hecke character `ν` correcting `R` to
   the parity of its own induction. The results `proposition48ExactStabilizerParityInheritance` and
   `IsSpaced.withCorrectedCharacter` keep the two properties for the corrected problem, whose
   induction degree is that of `R` (`inductionDegree_withCharacters`). `ih` solves it.
3. `proposition48AuxiliaryParityUntwist` untwists the solution to a cuspidal realization over
   `R.E` that is a weak automorphic induction of `R.ξ`, conjugate self-dual and supercuspidal
   at the child's auxiliary place.
4. The child is related to `Q` by ring isomorphisms `e : R.E ≃ K` and
   `e' : R.E' ≃ K · b(E')` with `R.ξ = Q.mackeyCharacter K b ∘ e'_*`, and the place
   `R.Ps.v` lies over `Q.Ps.v` through `e`. The realization `T₀` over `K` is the arithmetic
   pullback of the untwisted solution along `e⁻¹`. `proposition48MackeyChildTransport` makes
   its class a Mackey constituent of `b`. Its central character is unitary by
   `conjugateSelfDualUnitaryCentralCharacter` and `arithmeticComapUnitaryCentralCharacter`.
5. Supercuspidality at the image of the child's auxiliary place comes from
   `arithmeticComapSupercuspidalComponent`. At the image of the conjugate place, it comes from
   `conjugateSelfDualSupercuspidalConjPlace` (a conjugate self-dual class supercuspidal at a
   place is supercuspidal at the conjugate place) and the same pullback lemma. The image lies
   over `conjPlace Q.E Q.Ps.v` by `HarrisDatum.conjPlace_liesOver` and
   `finitePlaceEquiv_liesOver`. Since `L` has a unique place above `Q.Ps.v` and a unique place
   above its conjugate (parts of the validity of `Q`), `K` has at most one place above each
   (`finitePlacesAbove_subsingleton`), and the two places found are those places.

## Source

M. Harris, *The local Langlands conjecture for `GL(n)` over a `p`-adic field, `n < p`*,
Invent. Math. 134 (1998), Proposition 4.8 and its proof, printed pp. 201–203, where the
induction hypothesis gives cuspidal representations associated to the Mackey
constituents `I(a, i, ξ)` along a tower of prime steps. See also condition (4.12) in the proof of
Lemma 4.7, p. 204. Registered `harris-1998-local-langlands`. The construction treats
every proper intermediate field using the more general child construction.
