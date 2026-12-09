# The scalar of an opposite composition from its local coefficients

Let `σ` be a permutation of the blocks with `σ * σ = 1`, and `M₁`, `M₂` rational families
for the two opposite operators `π → σπ` and `σπ → σσπ`. The predicate
`OppositeCompositionIsScalar π σ hσ M₁ M₂ s c` (module `CocycleGammaComposition`) says
`c • M₂(σ s) ∘ M₁(s) = inducedIdentity π s hσ`. Here `inducedIdentity` identifies the
induction indexed by `σ * σ` with the original one.

## Results

- `scalar_of_inducedEndomorphism` (private): on an irreducible induced representation, an
  operator to the induction indexed by the identity permutation is a scalar multiple of
  `inducedIdentity`. This is the smooth Schur lemma
  `Schur.separableSmooth_scalarEndomorphism`.
- `oppositeCompositionIsScalar_of_coefficients`: let the induced representation
  `induced T B π s` be irreducible. Let `Λ`, `Λ'`, `Λ''` be linear forms on the source,
  the middle and the final induction, with `Λ ≠ 0` and `Λ'' ∘ inducedIdentity = Λ`.
  Suppose the two local coefficient equations
  `c₁ * Λ'(M₁(s) f) = Λ(f)` and `c₂ * Λ''(M₂(σ s) f) = Λ'(f)` hold. Then
  `OppositeCompositionIsScalar π σ hσ M₁ M₂ s (c₂ * c₁)`.

## Proof

By Schur's lemma the composition is `a • inducedIdentity` for some `a`. Applying the two
equations, `c₂ c₁ a Λ = Λ`. Since `Λ ≠ 0`, `c₂ c₁ a = 1`, which is the claim.

## Source

This is the algebraic step of Shahidi, *Fourier transforms of intertwining operators and
Plancherel measures for GL(n)* (1984), proof of Theorem 6.1, display (6.1.1), printed
page 107. There, for irreducible unitary non-degenerate `π₁` and `π₂`, the product of the
two local coefficients `C_χ(s, π₁ ⊗ π₂)` and `C_χ(-s, π₂ ⊗ π₁)` is the Plancherel constant
`μ(s, π₁ ⊗ π₂)`, which inverts the composition of the two opposite operators (printed
page 106). The algebraic step proved here assumes no unitarity: it needs only the two
coefficient equations and the irreducibility of the induced representation. Here the
equations have the form of Shahidi's relation (0.3), printed page 72, which involves the
inverse `C_χ(s, π)⁻¹`.
