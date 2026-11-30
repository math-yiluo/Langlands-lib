# Proposition 4.8 for one-place exact-stabilizer problems with even real degree and spaced weights

This module states one proposition and proves nothing.

`Harris.Proposition48AuxiliaryExactStabilizerSpacedStatement.{uF, uV}` says: for every
problem `Q : Proposition48Problem.{uF}` of the induction for Harris (1998), Proposition 4.8,

- if `Q.IsAuxiliaryExactStabilizerValid` (module `HarrisProposition48ExactStabilizerData`) and
- if `Q.IsSpaced` (module `HarrisProposition48SpacedData`),

then `Q.HasSolution.{uF, uV}` (module `HarrisProposition48InductionData`): there are a rank
`r` and a cuspidal class `c` of `GL_r` over the base field `Q.E` that is a weak automorphic
induction of the inducing character `Q.ξ`, regular algebraic, conjugate self-dual, and has a
supercuspidal component at the auxiliary place `Q.Ps.v`. This is exactly the four-part
existential conclusion of Proposition 4.8.

## The hypotheses

`IsAuxiliaryExactStabilizerValid` is the one-place hypothesis of the induction at the
original rank parity `[E' : E] − 1`. It asks only for the auxiliary place `Q.Ps`: normalized
reciprocity, the split imaginary quadratic field `K₀`, the tower `E ⊆ E' ⊆ L` with `L` the
normal closure of `E'/E`, the auxiliary place above `p` with compatible embeddings and unique
places of `L` above it and its conjugate, the algebraicity after twist at that parity,
relative regularity and conjugate inversion of `ξ`, and the auxiliary component of `ξ`
given by `χs`. In place of general position of the auxiliary Weil character it asks for
Harris's condition (4.12): the stabilizer of that character is exactly the expected one
(`GeneralPosition.HasExactWeilStabilizer`). The primary place `Q.P` and the primary local
character `Q.χ` are not constrained.

`IsSpaced` adds two clauses: the base field has even real degree (`HasEvenRealDegree`),
and `ξ` has weights at distance at least two above every archimedean place of the base
field (`IsRelativelySpaced`).

## Why this form

Harris proves Proposition 4.8 by induction over the tower of fields `E_i` and applies the
proposition to the characters `a(ξ) ∘ N` relative to those fields (pp. 201–203). The
problems that the induction meets are the Mackey children of a given problem. They satisfy
the hypotheses at the auxiliary place only, so the one-place hypothesis is the form in which
the proposition applies to them. Condition (4.12) on the auxiliary character is what Harris
imposes on the auxiliary characters he constructs in the proof of Lemma 4.7 (p. 204); general
position follows from it (`Langlands.Global.generalPositionOfExactStabilizer`).

The two spaced clauses restrict the proposition to the range of the theorem of Clozel and
Kottwitz with multiplicity in Henniart's form (Henniart 2001, §5.5, printed pp. 178–179),
through which the Library approaches Proposition 4.8. The fields of Henniart's construction
contain the real quadratic field of his §5.1 (printed p. 177), so they have even real
degree. The clauses pass to the Mackey children
(`Harris.Proposition48Problem.IsSpaced.of_auxiliaryMackeyChild`, module
`HarrisProposition48SpacedInheritance`) and through the parity correction of the induction
(`Harris.Proposition48Problem.IsSpaced.withCorrectedCharacter`, module
`HarrisProposition48SpacedData`).

The statement differs from `Proposition48ExactStabilizerSpacedStatement` (module
`HarrisProposition48MultiplicityStatement`) in its hypotheses: that statement is phrased in
terms of the exact-stabilizer datum, which also requires a primary place distinct from the
auxiliary one, and does not apply directly to one-place problems.

## Universes

`uF` is the universe of the local `p`-adic field of the problem; `uV` is the universe of the
local-factor data used by weak automorphic induction and by the supercuspidal component in
`HasSolution`. The number fields of `Proposition48Problem` lie in `Type`.

## Sources

- M. Harris, *The local Langlands conjecture for `GL(n)` over a `p`-adic field, `n < p`*,
  Invent. Math. 134 (1998): Proposition 4.8, printed p. 201; its proof, pp. 201–203;
  condition (4.12) in the proof of Lemma 4.7, p. 204. Registered `harris-1998-local-langlands`,
  SHA256 `7934239ea37d0b91f741ae70c2ac157fe5d619cda4dd992ac24e39ae460c375b`.
- G. Henniart, *Sur la conjecture de Langlands locale pour `GL_n`*, J. Théor. Nombres
  Bordeaux 13 (2001): §5.1, printed p. 177; §5.5, printed pp. 178–179. Registered
  `henniart-2001-langlands-locale-gln-jtnb`, SHA256
  `c9db009ee2f2e561d834b9e1ef07a8b27ff40d0edd19546d3351f38f39b2dac5`.

The one-place hypothesis, the exact-stabilizer form of the auxiliary condition and the two
spaced clauses are formalization choices for applying the proposition inside the induction,
not verbatim hypotheses of Harris.
