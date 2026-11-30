# An irreducible representation has a single slope

Lean module: `Langlands.Correspondence.Laumon.IrreducibleSingleSlopeProof`
(namespace `Langlands.Henniart.Laumon`).

## Result

`irreducibleSingleSlope : IrreducibleSingleSlopeStatement.{u₁, u₂, u₃, u₄}` proves the
statement of the module `Langlands.Correspondence.Laumon.SlopeCalculus` in its own universes:
let `K` be a nonarchimedean local field with separable closure `Ω`, `ℓ` a prime invertible in
the residue field of `K`, and `f : H →* (Ω ≃ₐ[K] Ω)` a topological embedding whose image
contains wild inertia. If `A` is an irreducible continuous ℓ-adic representation of `H` with a
finite model, of rank `r`, then its set of slopes `slopeSupport f A` is `{s(V)/r}`, where
`s(V) = ladicSwan f A`, and the slope summand `slopeSummand f A (s(V)/r)` is the whole space.

## Proof (as implemented)

The theorem applies `irreducibleSingleSlope_of_slopesExact`
(module `Langlands.Correspondence.Laumon.IrreducibleSingleSlopeReduction`), which proves
`SlopesExactStatement → IrreducibleSingleSlopeStatement` in the same universes, to
`slopesExact : SlopesExactStatement` (module `Langlands.Correspondence.Laumon.SlopesProof`).

The implication uses two clauses of `SlopesExactStatement`: the slope summands of `A` form an
internal direct sum of its space and each is stable under `H`. An irreducible representation
that is an internal direct sum of stable subspaces has exactly one nonzero summand `V_{μ₀}`,
equal to the whole space, so the slope set is `{μ₀}`. In the finite sum
`s(V) = ∑ᶠ μ, μ · dim V_μ` only `μ₀` contributes, so `s(V) = μ₀ · r` and `μ₀ = s(V)/r`, with
`r ≠ 0` because an irreducible representation is nonzero.

## Source

G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil*, Publ. Math. IHÉS 65 (1987), (2.1.2.4)–(2.1.2.5), p. 152.

## Dependencies

The module imports `Langlands.Correspondence.Laumon.IrreducibleSingleSlopeReduction` and
`Langlands.Correspondence.Laumon.SlopesProof`.
