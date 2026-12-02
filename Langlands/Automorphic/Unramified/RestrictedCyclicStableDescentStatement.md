# Cyclic stable descent, restricted to cusps supercuspidal at a conjugate pair

`Langlands.Automorphic.Unramified.RestrictedCyclicStableDescentStatement` is a
proposition definition. It restricts `CyclicStableDescentStatement`
(Arthur–Clozel, Lemma III.6.3; in prime degree, Theorem III.4.2(d)) to the
cuspidal classes to which the singleton branch of Harris's Proposition 4.8
applies it, and keeps only the conclusion that this application uses. The
definition is not proved in this module. The module proves that the
unrestricted statement, and its totally complex form, imply it.

Its universe parameters, in order, are `uF, uE, uV, uW`: `F` lives in `uF`,
`E` in `uE`, and `uV`, `uW` are the universes of the spectral presentations
over `F` and over `E`.

## The statement

**Fields.** `F` and `E` are number fields, `E` is an `F`-algebra, both are CM
fields (`NumberField.IsCMField`), `E/F` is Galois and `Module.finrank F E` is
prime. So `Gal(E/F)` is cyclic of prime order. The additive adele quotients of
`F` and `E` are compact; these are instance hypotheses required by the
vocabulary of cuspidal classes.

**The pair of places.** `v₀` is a finite place of `F` different from its
complex conjugate `Harris.conjPlace F v₀`. `w₀` is a place of `E` above `v₀`
and `wc` a place of `E` above `Harris.conjPlace F v₀`, and the hypotheses
`∀ w, w = w₀` and `∀ w, w = wc` say that each is the only place of `E` above
its place of `F`.

**The class.** `T` is a cuspidal realization over `E` of index `r` (matrix
rank `r + 1`). The hypotheses are:

1. `T` has unitary central character
   (`ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter T`);
2. `T.isoClass` has a supercuspidal component at `w₀.1`
   (`IsoClass.HasSupercuspidalComponent`: some realization of the class has a
   spectral presentation whose local component there is supercuspidal);
3. `T.isoClass` has a supercuspidal component at `wc.1`;
4. `T.isoClass` is `IsGaloisStable σ` for every `σ : E ≃ₐ[F] E`.

**Conclusion.** There is a cuspidal class `c` over `F` of the same index `r`
with `IsoClass.IsWeakBaseChangeOf T.isoClass c`: the class of `T` is a weak
base change of `c`.

## Comparison with the unrestricted statement

`CyclicStableDescentStatement` is stated for every cyclic extension `E/F` of
number fields, with a chosen generator `σ` of `Gal(E/F)` and a Hecke character
`η` of `F` with norm kernel (`η.HasNormKernel E`), and for every cuspidal `T`
over `E` with unitary central character that is stable under `σ`. Its
conclusion has four clauses: a cuspidal class `c` over `F` of which `T` is a
weak base change exists; for every `i < [E : F]` a twist of `c` by `η ^ i`
exists; the cuspidal classes of which `T` is a weak base change are exactly
these twists; and twists by different powers `η ^ i`, `η ^ j` with
`i, j < [E : F]` are different.

The restricted statement differs as follows.

- The degree is prime and both fields are CM fields.
- Hypothesis 4 is stated without a generator: stability under every element
  of `Gal(E/F)`. It contains stability under any generator.
- The pair of places and hypotheses 2 and 3 are added.
- Of the conclusion only the first clause, the existence of `c`, is kept. The
  three clauses on the twists are dropped; with them the character `η` leaves
  the statement.

## The two implications

- `restrictedCyclicStableDescent_of_cyclicStableDescentTC` proves the
  restricted statement from `CyclicStableDescentTCStatement`, the form of the
  unrestricted statement over a totally complex base. A CM field is totally
  complex. The Galois group has prime order `[E : F]`
  (`IsGalois.card_aut_eq_finrank`), so it is cyclic; the proof chooses a
  generator `σ` and a character `η` with norm kernel, which exists by
  `HeckeCharacter.cyclicNormKernelCharacter`, and applies the unrestricted
  statement to `T`, which is stable under `σ` by hypothesis 4. The first
  clause of its conclusion is the conclusion wanted. The CM structure of `E`,
  the pair of places and hypotheses 2 and 3 are not used.
- `restrictedCyclicStableDescent_of_cyclicStableDescent` proves it from
  `CyclicStableDescentStatement`, which gives the totally complex form by
  forgetting the instance `NumberField.IsTotallyComplex F`.

## Where the unrestricted statement is applied, and what is known there

In the reductions of Proposition 4.8 cyclic stable descent is a premise of the
singleton branch (for instance of
`Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchStatement`,
to which
`Langlands/Global/Arithmetic/HarrisProposition48ExactStabilizerRestrictedMultiplicityReductionProof.lean`
hands it). The branch passes it to its descent step,
`Proposition48MultiplicitySingletonDescentSelectionTCStatement`, which takes
the totally complex form as a premise. Two proofs call it, both with
`F := Q.E`, `E := D`, the step field of the problem `Q`, a generator of
`Gal(D/Q.E)`, a character `η` with norm kernel, and `T := S`, the class over
`D` of the descent step.

1. `Langlands.Global.Harris.proposition48DescentMultiplicityReduction`
   (`Langlands/Global/Arithmetic/HarrisProposition48DescentMultiplicityReduction.lean`),
   which derives the descent step from five named inputs, keeps the class
   `c₀` and the weak base change relation and discards the other three
   clauses.
2. `Langlands.Global.Harris.proposition48DescentTheorem12TwistReduction`
   (`Langlands/Global/Arithmetic/HarrisProposition48DescentTwistReductionProof.lean`),
   which derives one of these inputs,
   `Proposition48DescentTheorem12TwistStatement`, keeps only the third
   clause, and of it only the direction that every cuspidal class of which
   `S` is a weak base change is a twist of `c` by a power of `η`. It applies
   this to two such classes and concludes that one is the twist of the other
   by a character trivial on the norms from `D`.

The restricted statement keeps the clause of the first call and not that of
the second, because the fact drawn from the latter does not depend on cyclic
stable descent: for a cyclic extension, two cuspidal classes over the base
with a common weak base change have spectral systems with the same
residue-degree powers
(`CyclicStableDescentReduction.exists_sameResidueDegreePowers`), and then
they differ by the twist by a character trivial on norms by
`cyclicCuspidalFiber`, the Library's proof of Arthur–Clozel, Theorem III.3.1.

What is known of the data at these calls:

- `Q.E` is a CM field (a field of `Proposition48Problem`), `D` is a CM field
  (the instance `[IsCMField D]` of the descent step), and `D/Q.E` is Galois of
  prime degree: `Q.IsPrimeCyclicStep D`.
- Hypothesis 1 is the hypothesis `hunit` of the descent step, and hypothesis 4
  is its hypothesis `hstable`.
- The descent step also assumes that `S` is conjugate self-dual and a Mackey
  constituent of the trivial double coset. The restricted statement does not
  take these two facts as hypotheses.
- The pair of places and hypotheses 2 and 3 are not hypotheses of
  `Proposition48MultiplicitySingletonDescentSelectionTCStatement`. The proof
  that applies the descent step has them:
  `Langlands.Global.Harris.proposition48MultiplicitySingletonBranchTCReduction`
  (`Langlands/Global/Arithmetic/HarrisProposition48MultiplicitySingletonReductionTCProof.lean`)
  applies the step, in its step 7, to `S := T₀`, the transport to `D` of the
  solution of the child problem of the trivial double coset, and has by then
  `hne` (`v₀ := Q.Ps.v` is different from its complex conjugate, by
  `splitPlaceNeConjPlace`), the place `w₀` of `D` above `v₀` and the place
  `wc` above the conjugate with `huniq` and `huniqc` (each is the only one, by
  `proposition48AuxiliaryStepPlaces`), `hT₀sc` (a supercuspidal component of
  the class of `T₀` at `w₀`, by `arithmeticComapSupercuspidalComponent` from
  the child's solution), `hT₀scc` (the same at `wc`, by
  `conjugateSelfDualSupercuspidalConjPlace`), `hT₀u` and `hT₀stable`. The
  same facts are steps 2, 3 and 5 of the route described in
  `Langlands/Global/Arithmetic/HarrisProposition48ExactStabilizerMultiplicitySingletonReductionStatement.md`
  for the branch under the exact-stabilizer condition.

So a derivation of the descent step from the restricted statement needs the
supercuspidality of `S` at the two places among the hypotheses of the step.
This module does not state such a form of the descent step.

## Sources

J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced
Theory of the Trace Formula* (1989), Chapter III:

- Theorem 3.1, printed p. 201, for `E/F` cyclic: two cuspidal representations
  `π`, `π'` over `F` whose Satake parameters have the same `f_v`-th powers at
  almost all places satisfy `π' ≅ π ⊗ χ` for a character `χ` trivial on the
  norms from `E`;
- Theorem 4.2(d), printed p. 202, for `E/F` cyclic of prime degree `ℓ` and
  representations induced from cuspidal: if `Π` is cuspidal and `Π ≅ Π ∘ σ`,
  there is a cuspidal `π` lifting to `Π`; all such `π` are conjugate by tensor
  product by a power of `η`; they satisfy `π ≇ π ⊗ η`. Here `η` is a
  character of the idele classes of `F` vanishing exactly on the norms from
  `E`. The proof is on pp. 202–210;
- Lemma 6.3, printed p. 217, for `E/F` cyclic of any degree `ℓ`: if `π_E` is
  cuspidal and `π_E ≅ π_E^σ` for a generator `σ` of `Gal(E/F)`, there are
  exactly `ℓ` representations of `GL(n, 𝔸_F)` lifted by `π_E`, and they are
  the twists `π_F ⊗ η^i`, `0 ≤ i < ℓ`, of one of them, `π_F`, which is
  cuspidal. The proof shows that these `ℓ` twists are distinct, by comparing
  orders of poles at `s = 1`; so `π_F ≇ π_F ⊗ η` when `ℓ > 1`. The last line
  of the printed lemma reads `π_F ≅ π_F ⊗ η`. For `ℓ > 1` this is a misprint
  of the sign: it contradicts the distinctness shown in the proof, and
  Theorem 4.2(d) prints `π ≇ π ⊗ η` in prime degree
  (`Langlands/Automorphic/Unramified/CyclicTransferStatement.md` gives the
  same reading). In prime degree the lemma is part of Theorem 4.2.

M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field,
n < p*, Invent. Math. 134 (1998), proof of Proposition 4.8, printed p. 203:
in the case in which the set of Mackey classes over the intermediate field is
a singleton, the representation over that field "is already cuspidal and has
`q` distinct descents to cuspidal automorphic representations" over the base,
`q` being the prime degree of the step; the page gives no reference for the
descents. The auxiliary places have a single place above them in every field
of the tower (p. 200).

The statement is derived: it is the existence clause of Theorem III.4.2(d),
in the Library's vocabulary of weak base change (agreement of Hecke
eigenvalues at almost all places), for the classes that satisfy the added
hypotheses. Arthur and Clozel state no such restricted form.
