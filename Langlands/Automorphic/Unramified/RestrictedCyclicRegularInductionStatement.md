# Regular cyclic induction, restricted to cusps supercuspidal at a conjugate pair

`Langlands.Automorphic.Unramified.RestrictedCyclicRegularInductionStatement`
is a proposition definition. It restricts `CyclicRegularInductionStatement`
(Arthur–Clozel, Lemma III.6.4 with Theorem III.6.2; in prime degree, Theorem
III.4.2(e)) to the cuspidal classes to which the prime branch of Harris's
Proposition 4.8 applies it, and keeps only the conclusion that this branch
uses. The definition is not proved in this module. The module proves that the
unrestricted statement, and its totally complex form, imply it.

Its universe parameters, in order, are `uF, uE, uV, uW`: `F` lives in `uF`,
`E` in `uE`, and `uV`, `uW` are the universes of the spectral presentations
over `F` and over `E`.

## The statement

**Fields.** `F` and `E` are number fields, `E` is an `F`-algebra, `F` is a CM
field (`NumberField.IsCMField F`), `E/F` is Galois and `Module.finrank F E` is
prime. So `Gal(E/F)` is cyclic of prime order. No CM structure on `E` is
assumed. The additive adele quotients of `F` and `E` are compact; these are
instance hypotheses required by the vocabulary of cuspidal classes.

**The pair of places.** `v₀` is a finite place of `F` different from its
complex conjugate `Harris.conjPlace F v₀`. `w₀` is a place of `E` above `v₀`
and `wc` a place of `E` above `Harris.conjPlace F v₀`, and the hypotheses
`∀ w, w = w₀` and `∀ w, w = wc` say that each is the only place of `E` above
its place of `F`.

**The class.** `T` is a cuspidal realization over `E` of index `m` (matrix
rank `m + 1`) and `P` is a spectral presentation of `T`. The hypotheses are:

1. `T` has unitary central character
   (`ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter T`);
2. the local component `P.localComponent w₀.1` is supercuspidal;
3. `T.isoClass` has a supercuspidal component at `wc.1`
   (`IsoClass.HasSupercuspidalComponent`);
4. for every `σ : E ≃ₐ[F] E` with `σ ≠ 1`, `T.isoClass` is not
   `IsGaloisStable σ`;
5. for every `σ ≠ 1` there are a cuspidal realization `U` over `E` with a
   spectral presentation `Q` such that `U.isoClass` is the conjugate of
   `T.isoClass` by `σ` (`T.isoClass.IsGaloisConjugate σ U.isoClass`),
   `Q.localComponent w₀.1` is supercuspidal, and its isomorphism class is
   different from that of `P.localComponent w₀.1`;
6. there are a number field `M` over `E` (in the universe of `E`) and a
   unitary Hecke character `χ` of `M` such that `T.isoClass` is a weak
   automorphic induction of `χ`
   (`T.isoClass.IsWeakAutomorphicInductionOf χ`).

**Conclusion.** There are an index `r` and a cuspidal class `c` over `F` of
index `r` with `IsoClass.IsWeakInductionOf c T.isoClass`: `c` is weakly
induced from `T.isoClass`. The relation is witnessed by spectral presentations
of both classes, and it contains the rank equation
`r + 1 = (m + 1) · [E : F]` (`IsoClass.IsWeakInductionOf.rank_eq`).

## Comparison with the unrestricted statement

`CyclicRegularInductionStatement` is stated for every cyclic extension `E/F`
of number fields, with a chosen generator `σ` of `Gal(E/F)` and a Hecke
character `η` of `F` with norm kernel, and for every cuspidal `T` over `E`
with unitary central character that is stable under no `σ^i`,
`0 < i < [E : F]`. Its conclusion has four clauses: the rank equation, the
weak induction relation, stability of `c` under the twist by `η`, and
uniqueness of `c`.

The restricted statement differs as follows.

- The degree is prime and the base field is a CM field.
- Hypothesis 4 is stated without a generator. In a cyclic group of prime
  order the nontrivial elements are the powers `σ^i`, `0 < i < [E : F]`, of
  any generator `σ`, so it is the hypothesis of the unrestricted statement.
- The pair of places and hypotheses 2, 3, 5 and 6 are added.
- Of the conclusion only the existence of `c` and the weak induction relation
  are kept. The rank equation is not lost, since the relation contains it.
  Stability under the twist by `η` and uniqueness are dropped; with them the
  data `σ` and `η` leave the statement.

Hypothesis 5 has the form of the hypothesis of
`CyclicWeakInductionSupercuspidalStatement`, with `σ ≠ 1` in the place of the
powers of a generator. It is a condition on local components at `w₀`: the
global conjugates of `T` are not only different from `T` (hypothesis 4), their
components at `w₀` are different from that of `T`.

## The two implications

- `restrictedCyclicRegularInduction_of_cyclicRegularInductionTC` proves the
  restricted statement from `CyclicRegularInductionTCStatement`, the form of
  the unrestricted statement over a totally complex base. A CM field is
  totally complex. The Galois group has prime order `[E : F]`
  (`IsGalois.card_aut_eq_finrank`), so it is cyclic; the proof chooses a
  generator `σ`, whose order is `[E : F]`, and a character `η` with norm
  kernel, which exists by `HeckeCharacter.cyclicNormKernelCharacter`. For
  `0 < i < [E : F]` the power `σ^i` is not `1`, so hypothesis 4 gives the
  hypothesis of the unrestricted statement. The second clause of its
  conclusion is the conclusion wanted. Hypotheses 2, 3, 5 and 6, the pair of
  places and the presentation `P` are not used.
- `restrictedCyclicRegularInduction_of_cyclicRegularInduction` proves it from
  `CyclicRegularInductionStatement`, which gives the totally complex form by
  forgetting the instance `NumberField.IsTotallyComplex F`.

## Where the unrestricted statement is applied, and what is known there

The only application of regular cyclic induction in the reductions of
Proposition 4.8 is in the prime branch:
`Langlands.Global.Harris.proposition48ExactStabilizerPrimeBranch_of_inputs`
in
`Langlands/Global/Arithmetic/HarrisProposition48ExactStabilizerPrimeBranchReductionProof.lean`
(step 5 of that proof), which calls the totally complex form with
`F := Q.E`, `E := D`, the step field of the problem `Q`, and `T := T₀`, the
transport to `D` of the solution of the child problem of the trivial double
coset. It keeps the class and the weak induction relation and discards the
other clauses. At that point the proof has the following.

- `Q.E` is a CM field (a field of `Proposition48Problem`), and `D/Q.E` is
  Galois of prime degree: `Q.IsPrimeCyclicStep D`.
- `v₀ := Q.Ps.v`. It is different from its complex conjugate by
  `SplitPlaceNeConjPlaceStatement` (interface 12 of that reduction), applied
  to two clauses of `Q.IsAuxiliaryExactStabilizerValid`; the proof derives
  this as `hne` in its step 9.
- `Q.IsAuxiliaryExactStabilizerValid` contains `HasUniquePlaceAbove Q.L Q.Ps.v`
  and the same for the conjugate place, so `D` has a single place above each
  (`finitePlacesAbove_subsingleton`); the proof names these places `w₀` and
  `wc`.
- Hypothesis 1 is `hT₀u`, from conjugate self-duality of the solution of the
  child problem (interfaces 10 and 8).
- Hypothesis 2 is `hP`, for a presentation `P` taken from supercuspidality of
  `T₀` at `w₀` (`hT₀sc`, interface 9).
- Hypothesis 3 is `hT₀scc` (interfaces 11 and 9).
- Hypothesis 4 is `hns`, proved in step 4 from
  `Q.HasDistinctMackeyComponents D`.
- Hypothesis 5 is what step 8 of that proof constructs for the powers of a
  generator, as the hypothesis of
  `CyclicWeakInductionSupercuspidalTCStatement`: the conjugate `U` is the
  arithmetic transport of `T₀`, it is unitary and supercuspidal at `w₀`
  (interfaces 8 and 9, and uniqueness of `w₀`), it is a Mackey constituent of
  another double coset (interface 2), and `Q.HasDistinctMackeyComponents D`
  separates its component at `w₀` from that of `T₀`. The construction uses of
  `σ^i` only that it is not `1`.
- Hypothesis 6 is `hT₀mc : Q.IsMackeyConstituent D 1 T₀.isoClass`, which by
  definition says that `T₀.isoClass` is a weak automorphic induction of the
  Mackey character `Q.mackeyCharacter D 1`, a Hecke character of the number
  field `Q.mackeyField D 1` over `D`. This character is the norm pullback of
  `Q.ξ` (`Proposition48Problem.mackeyCharacter_one_eq_normComp`), and `Q.ξ`
  is unitary because it is conjugate inverse
  (`HeckeConjugateInverse.isUnitary_of_isConjugateInverse`), a clause of
  `Q.IsAuxiliaryExactStabilizerValid`.

Regular algebraicity is not among the hypotheses: at the application it is
known for the solution of the child problem of a normalized companion
problem, not for `T₀`.

## Sources

J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced
Theory of the Trace Formula* (1989), Chapter III:

- Definition 6.1 and Theorem 6.2, printed p. 215: for `E/F` cyclic, a
  representation of `GL(n, 𝔸_E)` induced from cuspidal has one and only one
  automorphically induced representation of `GL(nℓ, 𝔸_F)` (the printed rank
  `n` of the target is a slip; Definition 6.1 has `nℓ`);
- the proof of Theorem 6.2 in prime degree, printed p. 216: when `π_E` is not
  isomorphic to its conjugate, Theorem 4.2(e) gives the representation `π` of
  `GL(nℓ, 𝔸_F)` lifted by `π_E × π_E^σ × ⋯ × π_E^{σ^{ℓ-1}}`, with
  `π ⊗ η ≅ π`, and formulas (6.5), (6.6) and (6.2) show that it is
  automorphically induced from `π_E`;
- Lemma 6.4, printed p. 217: if `π_E` is cuspidal and not isomorphic to
  `π_E^{σ^i}` for `0 < i < ℓ`, the representation `π_F` so obtained is
  cuspidal;
- Theorem 4.2(e), printed p. 202, with its proof on pp. 202–210.

M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field,
n < p*, Invent. Math. 134 (1998), proof of Proposition 4.8, printed
pp. 202–203: in the case in which the constituent over the intermediate field
is not Galois-stable, the representation over the base is its automorphic
induction, by Lemma III.6.4 of Arthur–Clozel; the auxiliary places have a
single place above them in every field of the tower (p. 200).

The statement is derived: it is the existence clause of Lemma III.6.4, in the
Library's vocabulary of weak induction (agreement of Hecke eigenvalues at
almost all places, as in Definition III.6.1), for the classes that satisfy
the added hypotheses. Arthur and Clozel state no such restricted form.
