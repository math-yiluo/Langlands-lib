# The tower comparison of Hecke components, restricted to supercuspidal chains

`Langlands.Automorphic.Unramified.RestrictedTowerBaseChangeHeckeComponentStatement`
is a proposition definition. It is B6
(`TowerBaseChangeHeckeComponentStatement`) with hypotheses added: every
constituent of both chains, at every level of the tower, is supercuspidal at
every place above `v`, and the two compared local components are
supercuspidal. The conclusion is that of B6. This is the form of B6 used by
the variant of claim (2) in Remark 4.2 of the operator plan cited below. The
module does not prove the restricted statement. It proves that B6 implies it.

The module also defines the predicate
`PrimeCyclicBaseChangeTower.IsobaricChain.IsSupercuspidalAbove`.

The universe parameters are those of B6, in the order `uF, uK, uV, uW`: `F`
lives in `uF`, `K` and the levels of the tower in `uK`, and `uV`, `uW` are the
universes of the spectral presentations of the first and of the second chain.

## The predicate `IsSupercuspidalAbove`

Let `T : PrimeCyclicBaseChangeTower F K` be a prime cyclic tower whose levels
`T.level i` (intermediate fields of `K/F`, from `i = 0`, the bottom, to
`i = T.length`, the top) have compact adele quotients. For a chain
`D : T.IsobaricChain` and a finite place `v` of `F`,
`D.IsSupercuspidalAbove v` says: for every level `i`, every positive-rank
cuspidal class `c` in the isobaric datum `D i`, and every finite place `u` of
`T.level i` whose ideal lies over that of `v`, the class `c.2` has a
supercuspidal component at `u`
(`CuspidalOperatorRealization.IsoClass.HasSupercuspidalComponent.{uK, uV}`:
some cuspidal realization of the class has a spectral presentation, in
universe `uV`, whose local component at `u` is supercuspidal).

The condition covers all levels, the bottom and the top included. At the
bottom it concerns the class of `D 0`, which for a chain starting at `S` is
the transport of the class of `S` to the bottom level `T.level 0` along the
tower's bottom equivalence.

## The statement

The data and hypotheses of B6, as on the page of
`TowerBaseChangeHeckeComponentStatement`:

- number fields `F` and `K` with `[Algebra F K]` and compact adele quotients,
  a prime cyclic tower `T` from `F` to `K` with compact adele quotients at
  every level;
- chains `D`, `D'` along `T` that are unitary (`IsobaricChain.IsUnitary`) and
  successive weak base changes (`IsSuccessiveWeakBaseChange.{uF, uK, uV, uW}`);
- for `r : ℕ`, cuspidal realizations `S`, `S'` of rank `r + 1` over `F` with
  unitary central characters, at which `D` and `D'` start
  (`StartsAtCuspidal`);
- families `μ`, `μ' : Fin (r + 1) → HeckeCharacter K` of unitary Hecke
  characters at which `D` and `D'` end (`EndsAtHeckeFamily`, with witness
  universes `uV` and `uW`);
- a finite place `v` of `F` and a place `w` of `K` above it with
  `∀ w' : FinitePlacesAbove K v, w' = w`, so `w` is the only place of `K`
  above `v`;
- `¬ HeckeFamily.SameFiniteComponentsAt μ μ' w.1`: no bijection of the
  index sets matches the local characters `(μ i).finiteComponent w.1` with
  the `(μ' i).finiteComponent w.1`.

The added hypotheses:

1. `D.IsSupercuspidalAbove v` (witness universe `uV`) and
   `D'.IsSupercuspidalAbove v` (witness universe `uW`);
2. for the spectral presentations `P` of `S` and `P'` of `S'` over which the
   conclusion is quantified, `(P.localComponent v).IsSupercuspidal` and
   `(P'.localComponent v).IsSupercuspidal`.

**Conclusion** (that of B6):
`(P.localComponent v).isoClass ≠ (P'.localComponent v).isoClass`.

Since the tower and `w` are given, every level `T.level i` has exactly one
place above `v`: the places of `K` above two places of `T.level i` above `v`
lie above `v`, so they are `w`, and a place of `T.level i` is the one below
any place of `K` above it. Hypothesis 1 is therefore a condition at one place
per level.

## Comparison with B6, and the implication

The restricted statement only adds hypotheses 1 and 2. The theorem
`restrictedTowerBaseChangeHeckeComponent_of_towerBaseChangeHeckeComponent`
proves it from `TowerBaseChangeHeckeComponentStatement` at the same
universes, by forgetting them.

B6 has a second form, `TowerBaseChangeHeckeComponentTCStatement`, for a
totally complex base field. The restricted statement is stated for every base
field, so it does not follow from that form, and the module states no totally
complex restricted form.

## Why these hypotheses

B6 is derived from Arthur–Clozel III.4.2(c), III.5.1 and I.6.2 (see the page
of `TowerBaseChangeHeckeComponentStatement`): along the tower the local
component at the place above `v` of each datum is the base change of the
component one level below (III.5.1, since that place does not split), lifts
are unique (I.6.2), and at the top the component is the principal series of
the characters `(μ i).finiteComponent w.1`. For B6 itself, III.5.1 is needed
for every representation induced from unitary cuspidal data that occurs in a
chain.

The variant of claim (2) in Remark 4.2 of the plan assumes instead that the
constituents at all levels are cuspidal and supercuspidal at the place above
the auxiliary place, as they are in an induction over the levels of the
tower; the remark notes that in this form III.5.1 is applied only to a
cuspidal representation whose weak base change is a sum of cuspidal
representations that are supercuspidal at the place. Hypothesis 1 is this
condition, for every constituent at every level and at every place above `v`
(by the remark above, one place per level). Hypothesis 2 is the same
condition for the two compared components. The statement keeps B6's
hypothesis on the Hecke families at the top, and it adds no hypothesis
relating the constituents of consecutive levels beyond successive weak base
change.

## Where B6 is applied, and how the hypotheses arise there

In the Library, B6 is applied in
`Langlands/Global/Arithmetic/HarrisProposition48ExactStabilizerDistinctnessReduction.lean`:
`Proposition48Problem.hasDistinctMackeyComponents_of_tower` applies it (in
the form `TowerBaseChangeHeckeComponentAt`) to the chains of
`Proposition48Problem.exists_mackeyChain`, which start at two Mackey
constituents over an intermediate field `D` of `L/E` of different double
cosets and are built from unitary weak base changes at every step
(Arthur–Clozel III.4.2(c)). The intermediate constituents of these chains are
arbitrary, so hypothesis 1 is not available there.

In the induction for Harris's Proposition 4.8 under the stabilizer condition
(4.12), the chains can be built instead through Mackey constituents: at each
prime cyclic step `K ⊆ K'` of a tower from `D` to `L`, a Mackey constituent
over `K` that is supercuspidal above the auxiliary place has a unitary weak
base change to `K'` whose constituents are Mackey constituents over `K'`,
supercuspidal above the auxiliary place. They come from the solutions of
problems of smaller degree, as in the use of the remark in the proof of
Proposition 4.8 (line 888 of the plan: at each step of the tower the
induction supplies cuspidal representations over the upper field that are
supercuspidal at the place above the auxiliary place). For such chains, with
`v` the place of `D` above the auxiliary place and `w` the place of `L` above
`v`, hypothesis 1 holds, and hypothesis 2 holds when the two compared
components at `v` are supercuspidal, which is how the induction compares
them. The restricted statement is formulated for this construction.

## Sources

- Operator note, *Formalizing the large external inputs of the local
  Langlands correspondence for GL_n* (16 November 2026), registered as
  `operator-external-inputs-plan-2026-11-16` (folder fingerprint
  `c429afd5b4f28270a0619b3292f8825a9bfa77c3d842ac3a2a81fc2042cc0463`), file
  `external-inputs-plan.tex`: Section 2.2, B6, lines 197–198; Remark 4.2,
  lines 859–894, in particular the variant of (2), lines 884–886, and its
  use in the proof of Proposition 4.8, line 888; the
  comparison with the Library's statements, line 902 (the variant needs
  solutions of the Mackey constituents over every field of a tower) and
  line 921 (the choice between B6 and the variant).
- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced
  Theory of the Trace Formula* (1989), registered as
  `arthur-clozel-1989-base-change`: Theorem III.4.2(c), weak lifting of
  representations induced from cuspidal, printed p. 202 / PDF p. 216;
  Theorem III.5.1, strong lifting, printed p. 212 / PDF p. 226; Theorem
  I.6.2, local base change lifting of tempered representations, printed
  p. 51 / PDF p. 65.

The statement is an internal formulation: Arthur and Clozel state no
comparison along a tower, and the plan states the variant of (2) as part of
an argument, not as a separate statement.
