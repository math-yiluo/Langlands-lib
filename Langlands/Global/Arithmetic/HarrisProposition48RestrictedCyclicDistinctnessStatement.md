# Distinct supercuspidal Mackey components from restricted B6 and smaller problems

Module
`Langlands.Global.Arithmetic.HarrisProposition48RestrictedCyclicDistinctnessStatement`,
namespace `Langlands.Global.Harris`.

The module declares `universe uF uV`, sets `autoImplicit false`, and defines
one proposition, `Proposition48RestrictedCyclicDistinctnessStatement.{uF, uV}`.
It is not proved in this module.

## The statement

```lean
RestrictedTowerBaseChangeHeckeComponentStatement.{0, 0, uV, uV} →
  ∀ (Q : Proposition48Problem.{uF}) (D : IntermediateField Q.E Q.L),
    Q.IsAuxiliaryExactStabilizerValid → Q.IsSpaced →
    (∀ R : Proposition48Problem.{uF}, R.inductionDegree < Q.inductionDegree →
      R.IsAuxiliaryExactStabilizerValid → R.IsSpaced → R.HasParameterSolution.{uF, uV}) →
    Q.HasDistinctSupercuspidalMackeyComponents.{uF, uV} D
```

- The premise is restricted B6
  (`Langlands.Automorphic.Unramified.RestrictedTowerBaseChangeHeckeComponentStatement`),
  at fields in `Type` and with both witness universes `uV`: B6 for chains all
  of whose constituents are supercuspidal at the places above the given
  place, and for supercuspidal compared components.
- `Q` is a problem of the induction for Harris's Proposition 4.8 and `D` is
  any intermediate field of `Q.L/Q.E` (`Q.L` is a number field containing
  `Q.E'`; validity makes it a normal closure of `Q.E'/Q.E`).
- `Q.IsAuxiliaryExactStabilizerValid` is the one-place validity of `Q` under
  condition (4.12), and `Q.IsSpaced` says that `Q.E` has even real degree and
  that the character `Q.ξ` is relatively spaced.
- The third hypothesis: every problem `R` of smaller induction degree
  (`R.inductionDegree = Module.finrank R.E R.L`, the degree of the normal
  closure) that is valid in the same sense and spaced has a solution with the
  complex-place parameters of the induced representation
  (`R.HasParameterSolution`). In the induction for Proposition 4.8 this is
  the induction hypothesis.
- The conclusion is `Q.HasDistinctSupercuspidalMackeyComponents D`, the
  predicate of `HarrisProposition48RestrictedCyclicPrimeBranchStatement`: for
  `a`, `a'` in different double cosets of
  `Gal(L/D) \ Gal(L/E) / Gal(L/E')`, cuspidal realizations `T`, `U` of the same
  `GL_(r+1)` over `D` with unitary central characters that are Mackey
  constituents for `a` and `a'`, a place `w` of `D` above `Q.Ps.v` and a place
  `wc` of `D` above its complex conjugate, if `T` and `U` have supercuspidal
  components at `wc`, then for spectral presentations `P` of `T` and `P'` of
  `U` whose components at `w` are supercuspidal, these two components are not
  isomorphic.

## Comparison with `Proposition48ExactStabilizerDistinctnessStatement`

The published statement
(`HarrisProposition48ExactStabilizerDistinctnessStatement`) takes B6,
Arthur–Clozel III.4.2(c) for unitary isobaric data
(`CyclicPrimeIsobaricBaseChangeStatement`) and rigidity
(`CuspidalSpectralRigidityStatement`), and concludes
`HasDistinctMackeyComponents` for a prime cyclic step `D` with `[D : E]`
Mackey classes. The restricted statement differs as follows.

- B6 is replaced by restricted B6. III.4.2(c) and rigidity are not premises.
- The solutions of all valid spaced problems of smaller degree are a
  hypothesis, and `Q.IsSpaced` is added so that the problems built from `Q`
  are spaced.
- The hypotheses `Q.IsPrimeCyclicStep D` and
  `Nat.card (Q.MackeyIndex D) = Module.finrank Q.E D` are not present: the
  conclusion is asked for every intermediate field `D`.
- The conclusion is the weaker predicate
  `HasDistinctSupercuspidalMackeyComponents`, which only concerns
  constituents with supercuspidal components above `Q.Ps.v` and its
  conjugate; `HasDistinctMackeyComponents.hasDistinctSupercuspidalMackeyComponents`
  proves that the published predicate implies it.
- There is no totally complex form.

## Why it should hold

This is the variant of claim (2) of Remark 4.2 of the plan note, in the form
of restricted B6. A sketch of a proof, not a proof:

1. `L` has exactly one place above `Q.Ps.v` (a clause of validity), so `D`
   and every field between `D` and `L` have exactly one, and `Gal(L/E)` is a
   decomposition group, hence solvable. So there is a tower of prime cyclic
   steps from `D` to `L` (`PrimeCyclicBaseChangeTower`).
2. Let `T` be a Mackey constituent over `D` for `a` with supercuspidal
   component above `Q.Ps.v`. At each step `K ⊆ K'` of the tower, a Mackey
   constituent over `K` that is supercuspidal above `Q.Ps.v` has a unitary
   weak base change to `K'` all of whose constituents are Mackey constituents
   over `K'` that are supercuspidal above `Q.Ps.v`. By Mackey's formula the
   restriction to `K'` of the induction of the Mackey character is a sum of
   inductions of Mackey characters `ξ_b` over `K'`. Each `ξ_b` is the
   character of a Mackey child `R` of `Q`, a problem of smaller degree that
   is spaced. Mackey inheritance gives validity of `R` at the parity
   `[E' : E] − 1` of `Q`, while the third hypothesis asks for validity at
   the child's own parity `[R.E' : R.E] − 1`. Only the algebraicity clause
   depends on the index, and only through its parity
   (`isAlgebraicAfterTwist_add_two_iff`), so when the two indices have the
   same parity the inherited validity is already the required one, and when
   they do not it is not. To treat both cases uniformly the child is first
   normalized to its own parity
   (`proposition48AuxiliaryParityNormalization`), which replaces its
   character by a corrected character; when the two parities agree the
   correcting character is trivial and nothing changes. The corrected child
   is valid at its own parity
   (`proposition48ExactStabilizerParityInheritance`) and spaced, and the
   third hypothesis gives a solution of it. The determinant untwist of that
   solution (`proposition48AuxiliaryParityUntwist`) is a cuspidal class that
   is a weak automorphic induction of the original `ξ_b` and has
   supercuspidal components above the auxiliary place and its conjugate;
   transported to `K'`, it is the Mackey constituent of the step. The same
   sequence (normalize, solve the corrected child, untwist) is
   `Proposition48Problem.exists_parameterUntwistedSolution_of_spacedChild`
   in `HarrisProposition48ExactStabilizerRestrictedMultiplicityReductionProof`.
   This gives chains from `T` and from `U` along the tower with the property
   `IsSupercuspidalAbove`.
3. A chain of successive weak base changes that starts at a weak automorphic
   induction of the Mackey character ends at the family of its Galois
   conjugates over `L`, by the transport of attached spectral systems along
   field isomorphisms (`CuspidalArithmeticSpectralTransportStatement`, proved
   in the Library as `cuspidalArithmeticSpectralTransport`).
4. For different double cosets the two families do not have the same
   components at the place of `L` above `Q.Ps.v`, by (4.12): this is
   `Proposition48Problem.not_sameFiniteComponentsAt` in
   `HarrisProposition48ExactStabilizerDistinctnessReduction`.
5. Restricted B6 then gives the conclusion; its supercuspidality hypotheses
   are step 2 and the hypotheses of the predicate at `w`.

The supercuspidality of `T` and `U` at `wc` is not needed in this sketch; it
is part of the predicate because the restricted prime branch has it.

## Where the conclusion is used

The conclusion is a hypothesis of the restricted prime branch
`Proposition48RestrictedCyclicPrimeBranchStatement`
(`HarrisProposition48RestrictedCyclicPrimeBranchStatement`), for a prime
cyclic step `D` with `[D : E]` Mackey classes. In the published assembly
`proposition48ExactStabilizerRestrictedMultiplicityReduction`
(`HarrisProposition48ExactStabilizerRestrictedMultiplicityReductionProof`),
the published distinctness statement is applied inside the branch
hypothesis of the one-place induction
`Proposition48Problem.hasParameterSolution_of_isAuxiliaryExactStabilizerValid_of_isSpaced`
(same module), and its conclusion is passed to the old prime branch. In
that induction the strong induction hypothesis on the induction degree is
available at each problem `Q` as `ih'`, which has exactly the form of the
third hypothesis here; the branch hypothesis of the published induction
does not receive it.

## Sources

M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field,
n < p*, Invent. Math. 134 (1998), source `harris-1998-local-langlands`:
Proposition 4.8, printed p. 201, and its proof, printed pp. 201–203 (PDF
pp. 25–27), especially the case of `q` Mackey classes on p. 203; the
auxiliary places, with one place above them in every field of the tower,
p. 200.

The operator's plan note, source `operator-external-inputs-plan-2026-11-16`,
`external-inputs-plan.tex`: Remark 4.2, lines 859–894, with claim (2) at
line 869 and its variant at lines 884–886; line 902 (the variant needs
solutions of the Mackey constituents over every field of a tower between `D`
and the closure; these exist by the same recursion, being problems of smaller
degree); line 921 (the choice between B6 and the variant).

The statement is internal to the Library: Harris asserts the distinctness of
the local components in the proof of Proposition 4.8, and the plan argues it
in the variant of (2); neither states it in this form.
