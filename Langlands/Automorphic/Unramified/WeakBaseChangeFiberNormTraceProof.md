# Equal local traces on norm determinants in a fibre of weak base change: proof

Module `Langlands.Automorphic.Unramified.WeakBaseChangeFiberNormTraceProof`. The theorem
`Langlands.Automorphic.Unramified.weakBaseChangeFiberNormTrace` proves
[`WeakBaseChangeFiberNormTraceStatement`](WeakBaseChangeFiberNormTraceStatement.md) at all four
of its universes `{uF, uE, uV, uW}`, with no further hypothesis.

In words: let `E/F` be a cyclic extension of number fields with compact adele quotients, and let
`π`, `π'` be cuspidal automorphic representations of `GL_{r+1}` over `F` with a common weak base
change `Π` to `E`. At every finite place `v` of `F` where the local components `π_v`, `π'_v` of
the supplied presentations are irreducible and admissible, `tr π_v(f) = tr π'_v(f)` for every
Haar measure on `GL_{r+1}(F_v)` and every Schwartz–Bruhat function `f` supported on elements
whose determinant is a norm from `(F_v ⊗_F E)^×`.

## The proof

The proof is one application of two theorems of the Library:

- `weakBaseChangeFiberNormTraceReduction` (module
  `Langlands.Automorphic.Unramified.WeakBaseChangeFiberNormTraceReduction`) proves
  [`WeakBaseChangeFiberNormTraceReductionStatement`](WeakBaseChangeFiberNormTraceReductionStatement.md),
  which is the implication
  `CyclicCuspidalFiberStatement.{uF, uE, uV, uV} → WeakBaseChangeFiberNormTraceStatement.{uF, uE, uV, uW}`.
  From the two weak base-change witnesses it obtains spectral systems `s`, `s'` of the classes
  of `S`, `S'` and systems `a`, `a'` of the class of `T` that are arithmetic weak base changes
  of `s` and `s'`. As `a` and `a'` are attached to the same class, they have the same Euler
  polynomials, so `a'` is an arithmetic weak base change of both. It applies the fibre theorem
  through `CyclicCuspidalFiberStatement.of_common_weakBaseChange` to get a Hecke character `χ` of
  `F`, trivial on idele-class norms from `E`, with `S'` the twist of `S` by `χ ∘ det`. Then
  `distribution_eq_of_normTrivialDeterminantTwist` (module
  `Langlands.Automorphic.Unramified.NormTrivialDeterminantTwistTrace`) compares the two local
  traces, because `χ_v ∘ det` is `1` on the support of `f`.
- `cyclicCuspidalFiber` (module `Langlands.Automorphic.Unramified.CyclicCuspidalFiberProof`)
  proves [`CyclicCuspidalFiberStatement`](CyclicCuspidalFiberStatement.md) at all of its
  universes. This is Arthur–Clozel 1989, Chapter 3, Theorem 3.1: two cuspidal classes over `F`
  whose spectra have equal residue-degree powers at almost every place differ by a determinant
  twist by a Hecke character trivial on norms from `E`.

The theorem is `weakBaseChangeFiberNormTraceReduction.{uF, uE, uV, uW}` applied to
`cyclicCuspidalFiber.{uF, uE, uV, uV}`. Both lower presentations in the target have the
local-factor universe `uV`, so the fibre theorem is used with both of its attachment universes
equal to `uV`.

## Dependencies

The dependencies of `weakBaseChangeFiberNormTrace` were listed by walking the constants used in
the types and values of its declarations, down to Lean's core. They contain no declaration
named after a stable cyclic descent statement of Arthur–Clozel Chapter 3, a σ-discrete descent
statement, a σ-lift statement, the local cyclic base change statement, a stable cuspidal
descent trace identity, or the local Langlands correspondence. The proof uses only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

## Source

Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*
(1989), Chapter 1, §6.3(b), printed p. 57, uses the description of the fibres of base change
(Chapter 3, Theorem 3.1, printed p. 201) in the same way: the two representations of a fibre
differ by a character `χ ∘ det` with `χ` trivial on norms, so their local characters agree on the
image of the norm.
