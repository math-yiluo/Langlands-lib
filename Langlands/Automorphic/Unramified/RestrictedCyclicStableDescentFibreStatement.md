# Restricted cyclic stable descent with its fibre

`Langlands.Automorphic.Unramified.RestrictedCyclicStableDescentFibreStatement`
is a proposition definition. It has the hypotheses of
`RestrictedCyclicStableDescentStatement`, together with a Hecke character `η`
of `F` with norm kernel. Its conclusion has the four clauses of
`CyclicStableDescentTCStatement` (Arthur–Clozel, Theorem III.4.2(d)): a weak
descent, its twists by the powers of `η`, the description of all weak descents
by these twists, and the uniqueness of their exponents. The definition is not
proved in this module. The module proves that the statement implies
`RestrictedCyclicStableDescentStatement` and that
`CyclicStableDescentTCStatement` implies it.

Its universe parameters, in order, are `uF, uE, uV, uW`: `F` lives in `uF`,
`E` in `uE`, and `uV`, `uW` are the universes of the spectral presentations
over `F` and over `E`.

## The statement

**Fields.** `F` and `E` are number fields, `E` is an `F`-algebra, both are CM
fields (`NumberField.IsCMField`), `E/F` is Galois and `Module.finrank F E` is
prime. The additive adele quotients of `F` and `E` are compact. These are
instance hypotheses required by the vocabulary of cuspidal classes.

**The pair of places.** `v₀` is a finite place of `F` different from its
complex conjugate `Harris.conjPlace F v₀`. `w₀` is a place of `E` above `v₀`
and `wc` a place of `E` above `Harris.conjPlace F v₀`. The hypotheses
`∀ w, w = w₀` and `∀ w, w = wc` say that each is the only place of `E` above
its place of `F`.

**The character.** `η` is a Hecke character of `F` with
`η.HasNormKernel E`: its kernel is the group of norms from the idele classes
of `E`.

**The class.** `T` is a cuspidal realization over `E` of index `r` (matrix
rank `r + 1`). The hypotheses are:

1. `T` has unitary central character
   (`ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter T`);
2. `T.isoClass` has a supercuspidal component at `w₀.1`
   (`IsoClass.HasSupercuspidalComponent`);
3. `T.isoClass` has a supercuspidal component at `wc.1`;
4. `T.isoClass` is `IsGaloisStable σ` for every `σ : E ≃ₐ[F] E`.

**Conclusion.** There is a cuspidal class `c` over `F` of index `r` such that:

1. `IsoClass.IsWeakBaseChangeOf T.isoClass c`: the class of `T` is a weak base
   change of `c`;
2. for every `i < [E : F]` there is a cuspidal class `c'` over `F` with
   `IsoClass.IsFiniteOrderDeterminantTwist (η ^ i) c c'`, a twist of `c` by
   `η ^ i ∘ det`;
3. a cuspidal class `c'` over `F` has `T.isoClass` as a weak base change if
   and only if it is the twist of `c` by `η ^ i` for some `i < [E : F]`;
4. if `c'` is the twist of `c` by `η ^ i` and by `η ^ j`, with
   `i, j < [E : F]`, then `i = j`.

Clause 4 says that the twists of `c` by `η ^ i`, `i < [E : F]`, are pairwise
non-isomorphic. Since a twist by a fixed character of a fixed class is unique
(`IsoClass.IsFiniteOrderDeterminantTwist.target_unique`), clauses 2 to 4 say
that the weak descents of `T` are exactly `[E : F]` distinct classes, the
twists of any one of them by the powers of `η` below the degree.

## Comparison with the other statements

`RestrictedCyclicStableDescentStatement` has the same fields, places and
hypotheses on `T`, has no character `η`, and keeps only clause 1.
`restrictedCyclicStableDescent_of_fibre` proves it from the fibre statement.
The Galois group has prime order `[E : F]` (`IsGalois.card_aut_eq_finrank`),
so it is cyclic, and `HeckeCharacter.cyclicNormKernelCharacter` supplies a
character with norm kernel. The proof applies the fibre statement with this
character and keeps clause 1.

`CyclicStableDescentTCStatement` is stated for every cyclic extension `E/F` of
number fields with `F` totally complex, with a chosen generator `σ` of
`Gal(E/F)`, a character `η` with norm kernel, and every cuspidal `T` over `E`
with unitary central character that is stable under `σ`. Its conclusion is
clauses 1 to 4 word for word.
`restrictedCyclicStableDescentFibre_of_cyclicStableDescentTC` proves the
fibre statement from it. A CM field is totally complex, and the cyclic Galois
group of prime order has a generator `σ`, under which `T` is stable by
hypothesis 4. The CM structure of `E`, the pair of places and hypotheses 2
and 3 are not used.

## Sources

J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced
Theory of the Trace Formula* (1989), Chapter III:

- Theorem 3.1, printed p. 201, for `E/F` cyclic: two cuspidal representations
  over `F` whose Satake parameters have the same `f_v`-th powers at almost all
  places differ by the twist by a character trivial on the norms from `E`;
- Theorem 4.2(d), printed p. 202, with its proof on pp. 202–210, for `E/F`
  cyclic of prime degree `ℓ`: if `Π` is cuspidal and `Π ≅ Π ∘ σ`, there is a
  cuspidal `π` lifting to `Π`; all such `π` are conjugate by tensor product by
  a power of `η`; and `π ≇ π ⊗ η`. Here `η` is a character of the idele
  classes of `F` vanishing exactly on the norms from `E`. As `ℓ` is prime,
  `π ≇ π ⊗ η` gives `π ≇ π ⊗ η^k` for `0 < k < ℓ`, which is clause 4.

M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field,
n < p*, Invent. Math. 134 (1998), proof of Proposition 4.8, printed p. 203:
in the case where the set of Mackey classes over the intermediate field is a
singleton, the representation over that field "is already cuspidal and has
`q` distinct descents to cuspidal automorphic representations" over the base,
`q` being the prime degree of the step. Clauses 1 to 4 give these `q`
distinct descents.

The statement is derived: it is Theorem III.4.2(d), in the Library's
vocabulary of weak base change (agreement of Hecke eigenvalues at almost all
places), for the classes that satisfy the added hypotheses. Arthur and Clozel
state no such restricted form.
