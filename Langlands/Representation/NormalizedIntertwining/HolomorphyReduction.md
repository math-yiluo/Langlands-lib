# Reduction of Mœglin–Waldspurger §I.1 (2) and (3) to the rank-one and convergent cases

## Statements

The module states two implications between propositions of the modules in
`Langlands/Representation/NormalizedIntertwining/`, all at the universes `uF`, `uV`, and
imports exactly the modules of these propositions.

- `UnitaryIsomorphismReductionStatement`: the four propositions
  - `NormalizedCocycleStatement` (module
    `Langlands.Representation.NormalizedIntertwining.Cocycle`), the cocycle relation
    MW §I.1 (1) for normalized presentations;
  - `UnnormalizedPresentationExistence` (module
    `Langlands.Representation.NormalizedIntertwining.UnnormalizedExistence`), the existence
    of a presentation of `M(σ, π, ·)` for the self-dual Haar measure, for irreducible
    admissible blocks and every `σ`;
  - `InversionPairFactorsExistence` (module
    `Langlands.Representation.NormalizedIntertwining.PairFactorExistence`), the existence
    of the Rankin–Selberg pair factors `L`, `ε` of the pairs of `inv(σ)` that enter the
    normalizing factor `r(σ, π, ·)`;
  - `AdjacentUnitaryHolomorphyStatement` (module
    `Langlands.Representation.NormalizedIntertwining.AdjacentUnitaryHolomorphy`),
    holomorphy of `N((i i+1), π, ·)` at `s` for irreducible admissible unitarizable blocks
    when `Re(s_i - s_{i+1}) = 0`;

  together imply `UnitaryIsomorphismStatement` (module
  `Langlands.Representation.NormalizedIntertwining.UnitaryIsomorphism`), MW §I.1 (3):
  holomorphy of `N(σ, π, ·)` at `s` and bijectivity of its values, for irreducible
  admissible unitarizable blocks and `Re(s_i - s_j) = 0` on `inv(σ)`.
- `TemperedHolomorphyReductionStatement`: the same four propositions together with
  `TemperedStrictHolomorphyStatement` (module
  `Langlands.Representation.NormalizedIntertwining.TemperedStrictHolomorphy`), holomorphy
  and nonvanishing of `N(σ, π, ·)` at `s` for irreducible admissible tempered blocks when
  `Re(s_i - s_j) > 0` on `inv(σ)`, imply `TemperedHolomorphyStatement` (module
  `Langlands.Representation.NormalizedIntertwining.TemperedHolomorphy`), MW §I.1 (2):
  holomorphy and nonvanishing when `Re(s_i - s_j) ≥ 0` on `inv(σ)`.

Each is a Lean implication `P₁ → ⋯ → Pₖ → Q` between these propositions exactly as they
are stated in their modules.

## Origin

The implications isolate the formal part of the proofs of (2) and (3) in
C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
(1989), §I.1, printed pp. 607–609, from their analytic inputs.

- MW state (1)–(4) on printed p. 607. On p. 608 they refer for (1) and for the holomorphy
  in (3) to Shahidi, *Local coefficients and normalization of intertwining operators for
  GL(n)*, Compositio Math. 48 (1983), Theorem 3.1; Shahidi, Amer. J. Math. 106 (1984),
  Theorem 5.1; and Arthur, J. Funct. Anal. 84 (1989), Theorem 2.1. The rank-one case of this
  holomorphy is `AdjacentUnitaryHolomorphyStatement`.
- MW derive the bijectivity in (3) from the irreducibility of inductions of unitary
  representations. Under the hypothesis on `inv(σ)` alone it also follows from (1) and
  holomorphy: `σπ`, `σ⁻¹` and `σs` again satisfy the hypotheses of (3), and by (1) the
  composites `N(σ⁻¹, σπ, σs) N(σ, π, s)` and `N(σ, π, s) N(σ⁻¹, σπ, σs)` are the operators of
  the identity permutation, which are identities.
- For (2), MW take the case `Re(s_i - s_j) > 0` for all `i < j` from Borel–Wallach. They
  then decompose `N(σ, π, ·)` by (1) into operators of elementary symmetries, each covered by
  (3) or by the strict case, which gives holomorphy. Nonvanishing is reduced through (1), by
  composing with operators holomorphic by the part already proved, to the longest element of
  `S_m` at a parameter with `Re(s_i - s_j) ≥ 0` for all `i < j`, which is handled by the
  strict case and (3) after grouping the indices into intervals of constant `Re(s_i)`. In the
  hypotheses of `TemperedHolomorphyReductionStatement` the strict case is
  `TemperedStrictHolomorphyStatement`, assumed for the pairs of `inv(σ)` only, as in
  Waldspurger, *La formule de Plancherel pour les groupes p-adiques*, J. Inst. Math.
  Jussieu 2 (2003), Proposition IV.2.1, printed p. 284. Irreducible tempered representations
  of `GL_n(F)` (`n > 0`) are unitarizable (the Library's theorem `glTemperedUnitarity`), so
  the factors with `Re(s_i - s_j) = 0` fall under the unitary case.
- In the Library, holomorphy and values of `N(σ, π, ·)` are defined through normalized
  presentations (`IsNormalizedPresentation`), which involve a presentation of `M(σ, π, ·)`
  and the pair factors of `inv(σ)`. `UnnormalizedPresentationExistence` and
  `InversionPairFactorsExistence` supply these for every permutation, so that the
  operators of the composites and factors appearing in the argument above have normalized
  presentations to which `NormalizedCocycleStatement` applies.

## Remarks

- The analytic inputs are the hypotheses `AdjacentUnitaryHolomorphyStatement` and
  `TemperedStrictHolomorphyStatement`; the other three hypotheses are the cocycle relation
  and the existence of the data that define the normalized operators.
- This module states the implications and does not prove them.
