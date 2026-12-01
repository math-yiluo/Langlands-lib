# The restricted multiplicity inputs imply the one-place spaced Proposition 4.8

**Scope.** The module
`Langlands.Global.Arithmetic.HarrisProposition48AuxiliaryExactStabilizerSpacedReductionStatement`
defines two propositions in the namespace `Langlands.Global.Harris` and proves nothing:

* `Proposition48AuxiliaryExactStabilizerSpacedRestrictedReductionStatement.{uF, uV}`;
* `Proposition48AuxiliaryExactStabilizerSpacedRestrictedReductionTCStatement.{uF, uV}`.

Each is an implication from a conjunction of twenty-two inputs to
`Proposition48AuxiliaryExactStabilizerSpacedStatement.{uF, uV}` (module
`Langlands.Global.Arithmetic.HarrisProposition48AuxiliaryExactStabilizerSpacedStatement`):

```lean
∀ Q : Proposition48Problem.{uF},
  Q.IsAuxiliaryExactStabilizerValid → Q.IsSpaced → Q.HasSolution.{uF, uV}
```

that is, Harris (1998), Proposition 4.8, for the one-place problems with Harris's
condition (4.12) (`IsAuxiliaryExactStabilizerValid`, module
`HarrisProposition48ExactStabilizerData`) whose base field has even real degree and
whose inducing character has weights at distance at least two (`IsSpaced`, module
`HarrisProposition48SpacedData`).

## The premises

The premise of `Proposition48AuxiliaryExactStabilizerSpacedRestrictedReductionStatement`
is, character for character, the premise of the published
`Proposition48ExactStabilizerRestrictedMultiplicityReductionStatement.{uF, uV}` (module
`Langlands.Global.Arithmetic.HarrisProposition48MultiplicityStatement`): the same
twenty-two conjuncts with the same names, universe levels and order. The premise of
`Proposition48AuxiliaryExactStabilizerSpacedRestrictedReductionTCStatement` is, in the
same way, that of `Proposition48ExactStabilizerRestrictedMultiplicityReductionTCStatement.{uF, uV}`.
A textual comparison of the two definitions with the published ones shows that only the
conclusion differs:

| Published reduction | Conclusion | New statement | Conclusion |
| --- | --- | --- | --- |
| `Proposition48ExactStabilizerRestrictedMultiplicityReductionStatement` | `Proposition48ExactStabilizerSpacedStatement.{uF, 0, 0, 0, uV}` | `Proposition48AuxiliaryExactStabilizerSpacedRestrictedReductionStatement` | `Proposition48AuxiliaryExactStabilizerSpacedStatement.{uF, uV}` |
| `Proposition48ExactStabilizerRestrictedMultiplicityReductionTCStatement` | `Proposition48ExactStabilizerSpacedStatement.{uF, 0, 0, 0, uV}` | `Proposition48AuxiliaryExactStabilizerSpacedRestrictedReductionTCStatement` | `Proposition48AuxiliaryExactStabilizerSpacedStatement.{uF, uV}` |

The twenty-two inputs of the general premise are, in order: the rank-one case with
complex-place parameters (`Proposition48ExactStabilizerAuxiliaryRankOneStatement`), parity
normalization, parity untwist, parameter untwist, the Mackey step, the inheritance of
(4.12) by Mackey children and by the parity correction, distinctness of the Mackey
constituents, the prime and the restricted singleton branch with multiplicity, Harris's
Theorem 1.2 with multiplicity in Henniart's form
(`Harris1998Theorem12CuspidalMultiplicityStatement.{0, uV, uV}`), spectral rigidity,
isobaric invariance, the cyclic regular induction, orbit lift, stable descent and weak
induction supercuspidality inputs, the restricted supercuspidal weak base change, the
tower comparison of Hecke components, the prime cyclic isobaric base change, the
restricted complex-place weak base change, and the complex parameter bridge. The
Markdown of `HarrisProposition48MultiplicityStatement` and of the modules it imports
describes each of them and its source. In the totally complex premise the inputs 8–10
and 12–20 are their `TC` forms; inputs 1–7, 11, 21 and 22 are the same.

## The conclusion

`Proposition48AuxiliaryExactStabilizerSpacedStatement.{uF, uV}` concludes
`Q.HasSolution.{uF, uV}`, the four-part existential conclusion of Proposition 4.8 for the
problem `Q`: an index `r` and a cuspidal class of `GL_{r+1}(𝔸_E)` that is a weak automorphic
induction of `ξ`, regular algebraic, conjugate self-dual and supercuspidal at the auxiliary
place. It requires only the auxiliary place `Ps`, not the primary place of the published
datum, and so it is the form satisfied by the Mackey children of a cyclic step
(`Proposition48Problem.IsAuxiliaryMackeyChild`). The published conclusion
`Proposition48ExactStabilizerSpacedStatement` instead quantifies over the data
`IsProposition48ExactStabilizerSpacedDatum`, which also carry a primary place `P` above
`p` with `Ps.v ≠ P.v` and `Ps.v ≠ c(P.v)` (the published `IsProposition48Datum`, module
`HarrisSetup`). `IsAuxiliaryExactStabilizerValid` imposes no condition on the primary
place, so the published conclusion does not apply directly to a one-place problem.

## Provenance

The implication is internal to the Library: the induction inside the published restricted
multiplicity reductions runs over exactly the one-place problems with (4.12) and the two
spaced clauses, so its inputs give the one-place statement directly. The mathematics is
Harris's proof of Proposition 4.8 (M. Harris, *The local Langlands conjecture for `GL(n)`
over a `p`-adic field, `n < p`*, Invent. Math. 134 (1998), Proposition 4.8, printed p. 201,
its proof, printed pp. 201–203, and condition (4.12) in the proof of Lemma 4.7, printed
p. 204; registered `harris-1998-local-langlands`), run along the route with Theorem 1.2
with multiplicity (G. Henniart, *Sur la conjecture de Langlands locale pour `GL_n`*,
J. Théor. Nombres Bordeaux 13 (2001), §5.1, printed p. 177, and §5.5, printed
pp. 178–179; registered `henniart-2001-langlands-locale-gln-jtnb`). The one-place form is
the one in which Harris's induction applies the proposition to the characters `a(ξ) ∘ N`
relative to the fields of his tower.
