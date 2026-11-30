# Relative twisted Jacquet trace realization from single-factor realization

## Statement

Let `F` be a nonarchimedean local field of characteristic zero, `E/F` a cyclic
extension with generator `σ` (`IsCyclicAlgebra σ l`), and `σ` act entrywise on
`GL_n(E)` and on its standard block Levi products `M_B = ∏ᵢ GL_{Bᵢ}(E)`.
`TwistedLeviJacquetTraceRealizationReductionStatement.{u',v',z'}` is the
implication

`TwistedJacquetTraceRealizationStatement.{u',v',z'} →
TwistedLeviJacquetTraceRealizationStatement.{u',v',z'}`,

with `u'` the universe of `F`, `v'` that of `E` and `z'` that of the
representation spaces.

- The hypothesis is Rogawski's Proposition 7.1 for one general linear group:
  for a standard block parabolic of `GL_n(E)` with Levi `M_B`, Haar measures on
  `GL_n(E)` and on `M_B`, and a test function `f` on `M_B`, there is a test
  function `φ` on `GL_n(E)` such that, for every irreducible admissible
  representation with an intertwiner to its `σ`-twist, the twisted trace at `φ`
  equals the twisted trace at `f` of the unnormalized Jacquet module
  (`Parabolic.leviCoinvariants`) with the descended intertwiner.
- The conclusion is the same proposition relative to a Levi product: for block
  shapes `C` and `B` with `C.parabolic E ≤ B.parabolic E`, Haar measures `μ` on
  `M_B` and `ν` on `M_C`, and a test function `f` on `M_C`, there is a test
  function `φ` on `M_B` with `RealizesLeviJacquetTrace σ hCB μ ν f φ`. For every
  admissible finite-length representation `ρ` of `M_B` with an intertwiner `A`
  to `ρ ∘ σ`, the relative unnormalized Jacquet module `relJacquet hCB ρ` is
  then admissible and of finite length, and the twisted trace of `(ρ, A)` at `φ`
  equals that of `relJacquet hCB ρ` with `relJacquetSigmaIntertwiner σ hCB A`
  at `f`.

The conclusion strengthens the hypothesis in two directions. It replaces
`GL_n(E)` by a Levi product, and it allows finite-length representations, not
only irreducible ones. The test `φ` depends only on `f` and the two measures,
not on the representation.

`twistedLeviJacquetTraceRealizationReduction` proves the implication. The
module does not prove the hypothesis.

## Provenance

Rogawski's Proposition 7.1 concerns every `ε`-stable standard Levi subgroup
`M` of a connected reductive group `G`. He states it in dual form: the
transpose of the Jacquet map takes trace forms on `M` to trace forms on `G`.
The Library states it separately for `GL_n(E)` with a block Levi and for Levi
products relative to a refinement. This implication reduces the second
statement to the first. The reduction uses the fact that a Levi product is a
product of general linear groups, so that tests, Jacquet modules and traces
factor over the blocks. Neither source states the implication as a separate
result.

## Proof

`twistedLeviJacquetTraceRealization_of_single` proves the implication. The
theorem `twistedLeviJacquetTraceRealizationReduction` restates it in the form
of the reduction statement.

- **Rank zero.** If `n = 0`, then `C = B`. The relative projection has trivial
  kernel, so the relative coinvariant quotient map is an equivariant
  equivalence that carries `A` to the quotient intertwiner. By uniqueness of
  Haar measure, `ν` is a positive scalar multiple of `μ`, and the corresponding
  scalar multiple of `f` realizes the trace (`exists_lift_self`).
- **Positive rank.** Parabolic inclusion identifies `C` with the flattening of
  a refinement `S` of the blocks of `B`
  (`Aubert.exists_refinement_of_cuts_subset`).
  `exists_lift_of_irreducible` (module
  `Langlands.BaseChange.TwistedLeviJacquetIrreducible`) gives a test on `M_B`
  that realizes the relative Jacquet trace on all irreducible admissible
  σ-pairs. `realizesLeviJacquetTrace_of_irreducible` (module
  `Langlands.BaseChange.TwistedLeviJacquetDevissage`) extends the identity to
  admissible finite-length σ-pairs.

The irreducible step lifts product tests factor by factor with the hypothesis.
An irreducible σ-stable representation of `M_B` is the tensor product of
irreducible σ-stable factors. By Schur's lemma its twisting operator is a
scalar multiple of the tensor product of the factor operators, and the
relative Jacquet quotient carries the same scalar. Both traces factor through
the external tensor trace formula. The ratio of Haar scalars matches `μ` and
`ν`. Product tests span the test space, and the tests with a common lift form
a subspace.

The finite-length step is socle dévissage applied simultaneously to the
ambient and relative Jacquet traces. On a semisimple representation the
identity resolves into diagonal terms, each zero or an isomorphism. Otherwise
the twisting operator preserves the socle, and the relative Jacquet functor is
exact on the socle sequence.

## Sources

- J. D. Rogawski, *Trace Paley–Wiener theorem in the twisted case*,
  Trans. Amer. Math. Soc. 309 (1988), 215–229, Proposition 7.1 and Lemmas
  7.2–7.3, printed pp. 219–221. Literature ID
  `rogawski-1988-twisted-trace-paley-wiener`, SHA-256
  `86fbe930fc1db80a3a0f279db5d83af85b7e37dc7e041d813ebc9f5fdcb7c274`.
- J. Bernstein, P. Deligne and D. Kazhdan, *Trace Paley–Wiener theorem for
  reductive p-adic groups*, J. Analyse Math. 47 (1986), 180–192,
  Proposition 3.2(ii), printed p. 184, the untwisted version. Literature ID
  `bernstein-deligne-kazhdan-1986-trace-paley-wiener`, SHA-256
  `2f422d01982c19c65541cb15297694b573ec517220fe7ecd3c0ec180c8c1e472`.
