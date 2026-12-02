# Weak base change of a Mackey constituent along a prime cyclic step

Module `Langlands.Global.Arithmetic.HarrisProposition48MackeyCyclicStep`, namespace
`Langlands.Global.Harris.Proposition48Problem`. The universe `uF` is for the local fields
of the problems and `uV` for the spectral presentations.

For a Proposition 4.8 problem `Q` over `E` with inducing field `E'`, normal closure `L` and
global character `ξ`, an intermediate field `K` of `L/E` and `b ∈ Gal(L/E)`, the Library
defines the Mackey field `Q.mackeyField K b = K · b(E')`, the Mackey character
`Q.mackeyCharacter K b` (the conjugate character `b(ξ)` composed with the norm from
`K · b(E')` to `b(E')`) and the Mackey constituents `Q.IsMackeyConstituent K b c` (cuspidal
classes `c` over `K` that are weak automorphic inductions of the Mackey character). This
module moves a Mackey constituent up one prime cyclic step `K ⊆ K'` inside `L/E`.

## Definition

For a positive-rank cuspidal class `d` over `K`, `IsSupercuspidalMackeyClass Q K d` says that `d` is a
Mackey constituent of some `a ∈ Gal(L/E)` over `K`, and `d` is supercuspidal at every finite
place of `K` above the auxiliary place `Q.Ps.v`.

## Results

- `mackeyCharacter_comp_ideleClassNorm`: for `K ≤ K'`, the Mackey character of `b` over `K'`
  is the Mackey character of `b` over `K` composed with the idele-class norm from
  `K' · b(E')` to `K · b(E')`.
- `exists_supercuspidalMackeyWeakBaseChange` (the step). Let `Q` satisfy the one-place
  exact-stabilizer hypotheses (`IsAuxiliaryExactStabilizerValid`) and the spacing conditions
  (`IsSpaced`), and suppose (`ih`) that every problem of smaller induction degree with the
  same two properties has a solution with induced complex-place parameters
  (`HasParameterSolution.{uF, uV}`). Let `K ≤ K'` be intermediate fields of `L/E` with `K'/K`
  Galois of prime degree, and let `T` be a Mackey constituent of `b` over `K`. Then there is
  isobaric data `DE` over `K'` that is unitary and a weak base change of `T`
  (`IsobaricData.IsWeakBaseChangeOf`, with `T` read by `IsobaricData.ofCuspidal`), whose
  members all have the same rank, with `1` or `[K' : K]` members, each satisfying
  `IsSupercuspidalMackeyClass Q K'`.

## Proofs

*The Mackey characters.* Both characters are `b(ξ)` composed with a norm to `b(E')`. The norms
compose by `ideleClassNormTower`.

*The step.* Write `M = K · b(E')` and `M₁ = K' · b(E') ⊇ M`.

1. An arithmetic class family `cl` comes from `localRelativeClassFormation` and
   `globalFundamentalClassStatement`. The Mackey characters of `b` over `K` and over `K'`
   are relatively regular and conjugate inverse (`mackeyCharacter_inherits`), hence unitary
   (`HeckeConjugateInverse.isUnitary_of_isConjugateInverse`).
2. Since `[K' : E] = [K : E] · [K' : K] > 1`, `exists_supercuspidalMackeyConstituent`
   (module `HarrisProposition48GeneralMackeyConstituent`) gives one Mackey constituent `S'` of
   `b` over `K'`, supercuspidal above `Q.Ps.v`. By the character identity it is a weak
   automorphic induction of `Q.mackeyCharacter K b ∘ N_{M₁/M}`.
3. `M₁` is the compositum of `M` and `K'` in `L/K`. It contains `K'`, and an element of
   `Gal(L/K)` fixing `M` and `K'` fixes `K' ⊔ M ⊇ M₁`
   (`IntermediateField.fixingSubgroup_sup`). So
   `exists_mackeyReciprocityConstituent_equiv_of_compositum` (module
   `InducedReciprocityMackeyCompositum`) identifies, for each `g ∈ W_{L/K}` with image `σ`
   in `Gal(L/K)`, the Mackey constituent at `g` of the restriction to `W_{L/K'}` of
   `Ind_{W_{L/M}}^{W_{L/K}} (Q.mackeyCharacter K b ∘ τ_M)` with the reciprocity induction over
   `K'` of `(Q.mackeyCharacter K b ∘ N_{M₁/M}) ∘ f_g`, for a field `M'_g` and the restriction
   `f_g : M'_g ≃ M₁` of `σ`.
4. For each `g`, the class `πE g` over `K'` is the arithmetic pullback of `S'` along the
   restriction `τ_g` of `σ` to `K'`. By `IsWeakAutomorphicInductionOf.arithmeticComap` it is
   a weak automorphic induction of the character of step 3. With `weakInductionAssociation`
   and the equivalence of step 3, it is weakly associated with the Mackey constituent at `g`.
   It is unitarizable because its central character is unitary
   (`hasUnitaryCentralCharacter_of_isWeakAutomorphicInductionOf`, module
   `WeakAutomorphicInductionUnitaryCentralCharacter`, and
   `isUnitarizable_of_hasUnitaryCentralCharacter`).
5. `exists_isWeakBaseChangeOf_mackeyConstituents` (module `HenniartMonomialCyclicStep`), for
   the monomial class `T` and the classes `πE g`, gives representatives `x i` of the double
   cosets, `1` or `[K' : K]` of them, with the isobaric sum of the `πE (x i)` unitary, of
   equal ranks, and a weak base change of `T`. This sum is `DE`.
6. Let `τ' ∈ Gal(L/E)` be the inverse of the image of `x i`; it restricts to the inverse
   `σ'` of `τ_{x i}` on `K'`. The class `πE (x i)` is the Galois conjugate `galoisConj σ' S'`,
   so `proposition48MackeyConstituentGaloisConjugate` makes it a Mackey constituent of
   `τ' * b` over `K'`. It is supercuspidal at every place `w` of `K'` above `Q.Ps.v` by
   `arithmeticComapSupercuspidalComponent`, since the place corresponding to `w` under `τ_g`
   also lies above `Q.Ps.v` by `finitePlaceEquiv_liesOver`, since `τ_g` fixes `E`.

## Source

M. Harris, *The local Langlands conjecture for `GL(n)` over a `p`-adic field, `n < p`*,
Invent. Math. 134 (1998), Proposition 4.8 and its proof, printed pp. 201–203, where the
restriction of the monomial representation to a cyclic step is decomposed into Mackey
constituents and the induction hypothesis supplies cuspidal representations for them.
Registered `harris-1998-local-langlands`. Weak base change is in the sense of J. Arthur and
L. Clozel, *Simple algebras, base change, and the advanced theory of the trace formula*, Ann.
of Math. Studies 120 (1989), Chapter III, Definition 1.1, p. 199. The step follows from Mackey's formula on the Weil-group side
(J.-P. Serre, *Linear representations of finite groups*, 1977, §7.3, Proposition 22)
and the comparison of unramified Euler polynomials.
