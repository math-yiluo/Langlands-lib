# Singularities along root hyperplanes: the proof

Module `Langlands.Global.AdelicRootHyperplaneProof` proves the propositions of
`Langlands.Global.AdelicRootHyperplaneStatement`, unchanged, with all their binders,
hypotheses and the universe `u`:

- `Langlands.Global.intertwiningRootHyperplane` proves
  `Langlands.Global.IntertwiningRootHyperplaneStatement.{u}`;
- `Langlands.Global.eisensteinRootHyperplane` proves
  `Langlands.Global.EisensteinRootHyperplaneStatement.{u}`;
- `Langlands.Global.rootHyperplaneSingularities` proves their conjunction
  `Langlands.Global.RootHyperplaneSingularitiesStatement.{u}`.

This is Bernstein–Lapid, Theorem 2.3 (6), over number fields, in the local form of the
Corollary at the end of their §8.6. For a parabolic `P = MU` with root presentation `r`
over a number field `F`, and in the settings of the two statements:

- for every continuation `λ ↦ ∑ i, coeff i λ * ψ i g` of `M(w, λ)φ` whose coefficients are
  meromorphic in linear coordinates with one domain `D`, and which agrees with
  `M(w, λ)φ` on an `R`-regular region;
- for every pointwise meromorphic continuation `EP` of `E(φ, λ)` with domain `DP`, which
  agrees with `E(φ, λ)` on an `R`-regular region;

and for every linear coordinate system `e : ℂⁿ ≃ₗ[ℂ] X^*(P) ⊗ ℂ` and every `s₀ ∈ ℂⁿ`, there
are a finite set `S` of roots of `A` in the unipotent radical of `P`, an exponent `m` and
an open neighborhood `W` of `s₀` such that, for every adelic point `g`, the continuation at
`e s` multiplied by `(∏ β ∈ S, r.rootFunctional hA hT β (e s - e s₀)) ^ m` agrees, for
`s ∈ W` with `e s` in the domain, with a function complex differentiable on `W`. The roots,
the exponent and the neighborhood do not depend on `g`.

## Lean proof

Each theorem is one application of results proved elsewhere in the Library; the module
adds no other argument.

- `Langlands.Global.rootHyperplaneReduction` (module
  `Langlands.Global.AdelicRootHyperplaneReduction`) proves
  `RootHyperplaneReductionStatement.{u}`: from `PositiveChamberNonemptyStatement.{u}` and
  `RootHyperplaneContinuationStatement.{u}` follows
  `RootHyperplaneSingularitiesStatement.{u}`. Its two halves are
  `intertwiningRootHyperplane_of_continuation` and
  `eisensteinRootHyperplane_of_continuation` in the same module. Each transfers the
  cleared form from one particular continuation to the given one: both agree with
  `M(w, λ)φ` (resp. `E(φ, λ)`) on the regular region, which contains a nonempty open set
  in linear coordinates. By the identity theorem for meromorphic functions they agree
  where both are defined, and by continuity the cleared form passes to the given
  continuation.
- `Langlands.Global.positiveChamberNonempty` (module
  `Langlands.Global.AdelicPositiveChamberProof`) proves
  `PositiveChamberNonemptyStatement.{u}`: for connected reductive `G` some parameter is
  `0`-regular.
- `Langlands.Global.intertwiningRootHyperplaneContinuation` (module
  `Langlands.Global.AdelicIntertwiningRootHyperplaneContinuationProof`) proves
  `IntertwiningRootHyperplaneContinuationStatement.{u}`: one continuation of `M(w, λ)φ`
  whose poles are locally cleared by products of unipotent root forms.
- `Langlands.Global.eisensteinRootHyperplaneContinuation` (module
  `Langlands.Global.AdelicEisensteinRootHyperplaneContinuationProof`) proves
  `EisensteinRootHyperplaneContinuationStatement.{u}`: the same for one pointwise
  continuation of `E(φ, λ)`.

`RootHyperplaneContinuationStatement` (module
`Langlands.Global.AdelicRootHyperplaneContinuationStatement`) is the conjunction of the
last two statements, so

- `intertwiningRootHyperplane` is
  `intertwiningRootHyperplane_of_continuation positiveChamberNonempty intertwiningRootHyperplaneContinuation`;
- `eisensteinRootHyperplane` is
  `eisensteinRootHyperplane_of_continuation positiveChamberNonempty eisensteinRootHyperplaneContinuation`;
- `rootHyperplaneSingularities` is `rootHyperplaneReduction positiveChamberNonempty`
  applied to the pair of the two continuation theorems.

The theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Sources

J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*,
J. Amer. Math. Soc. 37 (2024):

- Theorem 2.3 (6), p. 191: the singularities of `M(w, λ)φ` are along root hyperplanes,
  and so are those of `E(φ, λ)`;
- §8.6, pp. 225–226: the proof of (6), and the Corollary at the end of §8.6, p. 226, whose
  local product form `(∏_{β ∈ Φ_P} ⟨λ - λ₀, β^∨⟩^k) E(φ, λ)` near `λ₀` is the form of the
  statements.

Only the number field case is proved. The arguments for the two continuations and
their sources are described in `AdelicIntertwiningRootHyperplaneContinuationProof.md`
and `AdelicEisensteinRootHyperplaneContinuationProof.md`.
