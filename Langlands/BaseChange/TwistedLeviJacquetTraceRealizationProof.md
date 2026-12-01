# Relative twisted Jacquet trace realization on Levi products of `GL_n`

`Langlands.BaseChange.TwistedLeviPaleyWiener.twistedLeviJacquetTraceRealization`
proves `TwistedLeviJacquetTraceRealizationStatement.{u, v, z}` from
`Langlands.BaseChange.TwistedLeviJacquetTraceRealizationStatement`. All three
universe parameters are free, and the theorem has no hypotheses.

## Statement proved

Let `F` be a nonarchimedean local field of characteristic zero, and let `E/F`
be a cyclic extension of degree `l` with generator `σ` (`IsCyclicAlgebra σ l`).
The automorphism `σ` acts entrywise on the Levi products
`M_B = ∏ᵢ GL_{Bᵢ}(E)` of `GL_n(E)`. Let `C` be a refinement of a block shape `B`
(`hCB : C.parabolic E ≤ B.parabolic E`). Let `μ` and `ν` be arbitrary Haar
measures on `M_B` and `M_C`, and let `f` be a test function on `M_C`. Then
there is a test function `φ` on `M_B` with
`RealizesLeviJacquetTrace σ hCB μ ν f φ`. This `φ` serves every admissible
finite-length representation `ρ` of `M_B` on a complex space in `Type z` and
every intertwiner `A` from `ρ` to `ρ ∘ σ`. For each such pair:

- the unnormalized relative Jacquet module `relJacquet hCB ρ` is admissible
  and of finite length;
- the twisted trace of `(ρ, A)` at `φ` with respect to `μ` equals the twisted
  trace at `f` with respect to `ν` of `relJacquet hCB ρ` with the descended
  intertwiner `relJacquetSigmaIntertwiner σ hCB A`.

The statement includes the trivial extension (`l = 1`), rank zero (`n = 0`) and
the case `C = B`.

This is Rogawski's Proposition 7.1 for the standard parabolic subgroups
`relParabolic E B C` of the Levi products of `GL_n(E)`. The paired Markdown of
the statement module describes how the unnormalized convention compares with
Rogawski's normalized one.

## Proof

The proof is one application:

```
twistedLeviJacquetTraceRealizationReduction twistedJacquetTraceRealization
```

- `Langlands.BaseChange.twistedJacquetTraceRealization`, in module
  `Langlands.BaseChange.TwistedJacquetTraceRealizationProof`, proves
  `TwistedJacquetTraceRealizationStatement.{u, v, z}`. This is Rogawski's
  Proposition 7.1 for a standard block parabolic of a single `GL_n(E)`. One
  ambient test realizes a given Levi test on the unnormalized Jacquet modules
  of all irreducible admissible σ-pairs. The proof derives the needed uniform
  stable-image Jacquet surjectivity on the compact permutation representation
  `ℂ[GL_n(E)/K]` from Renard's uniform compression stabilization (VI.9.1).
- `Langlands.BaseChange.TwistedLeviPaleyWiener.twistedLeviJacquetTraceRealizationReduction`,
  in module `Langlands.BaseChange.TwistedLeviJacquetTraceRealizationReduction`,
  proves `TwistedLeviJacquetTraceRealizationReductionStatement.{u, v, z}`. This
  is the implication from the single-group statement to the Levi-product
  statement at the same universe parameters.
  - **Rank zero.** Here `C = B`, the relative Jacquet quotient map is an
    equivariant equivalence, and a Haar rescaling of `f` realizes the trace.
  - **Positive rank.** `C` is the flattening of a refinement of the blocks of
    `B`. The single-group theorem lifts product tests factor by factor. The
    tensor decomposition of irreducible σ-stable representations of `M_B`,
    together with Schur's lemma, gives the identity on irreducible admissible
    σ-pairs. Socle dévissage extends it to admissible finite-length σ-pairs.
  - In both cases the reduction proves admissibility and finite length of
    `relJacquet hCB ρ`.

So the reduction's hypothesis is a published theorem at the same universe
parameters, and its conclusion is the target.

## Sources

- J. D. Rogawski, *Trace Paley–Wiener theorem in the twisted case*,
  Trans. Amer. Math. Soc. 309 (1988), 215–229, Proposition 7.1, printed
  pp. 219–221 (PDF pp. 5–7). Literature ID
  `rogawski-1988-twisted-trace-paley-wiener`, SHA-256
  `86fbe930fc1db80a3a0f279db5d83af85b7e37dc7e041d813ebc9f5fdcb7c274`.
- D. Renard, *Représentations des groupes réductifs p-adiques*, French edition
  dated 9 July 2026, VI.9.1, printed pp. 195–197. This is the uniform
  stabilization used by the single-group theorem. Literature ID
  `renard-2026-representations-groupes-reductifs-padiques`, SHA-256
  `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
