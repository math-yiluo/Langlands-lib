# The composition of the two opposite two-block intertwiners is a scalar

Let `π = twoBlockFactors π₀ π₁` have ranks `m + 1` and `n + 1`, with central characters
`ω 0`, `ω 1`. Let `π' = twoBlockFactors π₁ π₀` be the exchanged pair, with central
characters `ω' 0`, `ω' 1`, and `τ` the transposition. Let `M₁` and `M₂` be unnormalized
presentations, for a σ-finite Haar measure `ν`, of the two opposite intertwiners
`π → τπ` and `τπ → ττπ`.

## Results

- `coefficient_of_relation`: from a relation `k a Λ'(M f) = b Λ(f)` with `b ≠ 0`, the
  coefficient form `(k a / b) Λ'(M f) = Λ(f)`.
- `leviOppositeCompositionIsScalar`: let `C₁` be the Levi-stabilized local coefficient of
  `(π₀, π₁)` and `C₂` that of `(π₁, π₀)`
  (`IsLeviShahidiLocalCoefficientFor`), for the product measures of `ν`, the Jacquet
  measures `μJ`, `μJ'` (exchanged for `C₂`) and the nonzero Whittaker functionals `ℓ₀`, `ℓ₁`.
  Let `J`, `J'` be Whittaker functionals of Shahidi's source inductions of `(π₀, π₁)` and
  `(π₁, π₀)`, analytic on flat families and equal to the Jacquet integrals on cell vectors.
  Assume both inductions are of Whittaker type at every parameter. Let `s` be a parameter
  such that
  - `M₁` is regular at `s` and `M₂` at `τ s`;
  - `induced T₀ B₀ π s` is irreducible;
  - the source functional `leviSourceFunctional ψ J s` is nonzero;
  - the denominators of `C₁` at `q^{-(s₀-s₁)}` and of `C₂` at `q^{-(s₁-s₀)}` do not vanish.

  Then `M₂(τ s) ∘ M₁(s)`, multiplied by
  `(ω' 0 (-1))^(-(m+1)) C₂(q^{-(s₁-s₀)}) · (ω 0 (-1))^(-(n+1)) C₁(q^{-(s₀-s₁)})`,
  is the identity map `inducedIdentity`.

## Proof

The half-plane equation `leviCoefficientEquation_halfPlane` and its continuation
`leviCoefficientEquation_of_halfPlane` (module `CocycleLeviContinuation`) give the relation
for `M₁` at `s`. The same results for the exchanged pair hold for every presentation of
its intertwiner. With `leviOppositeCoefficientEquation` (module `CocycleLeviOpposite`)
they give the relation for `M₂` at `τ s`. In coefficient form (`coefficient_of_relation`),
the two relations are the hypotheses of `oppositeCompositionIsScalar_of_coefficients`
(module `CocycleCompositionCoefficient`). There `Λ` is the source functional at `s`, `Λ'`
the target functional at `s`, and `Λ''` is `Λ` composed with `inducedIdentityInv`, which
agrees with `Λ` through `inducedIdentity` by `inducedIdentityInv_inducedIdentity`.

## Source

F. Shahidi, *Fourier transforms of intertwining operators and Plancherel measures for
GL(n)* (1984), proof of Theorem 6.1, display (6.1.1), printed page 107: for irreducible
unitary non-degenerate `π₁` and `π₂`, the product of the local coefficients of `(π₁, π₂)`
at `s` and of `(π₂, π₁)` at `-s` inverts the composition of the two opposite intertwining
operators. The result here assumes no unitarity; it uses the two coefficient relations and
the irreducibility of the induced representation at `s`. Here the signed lifts of the
Weyl element contribute the central-character factors `ω(-1)^(-(n+1))` and
`ω'(-1)^(-(m+1))`.
