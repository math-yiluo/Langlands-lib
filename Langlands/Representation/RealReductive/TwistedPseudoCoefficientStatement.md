# Twisted pseudo-coefficients of the cohomological representation of `GL_n(ℂ)`

Module `Langlands.Representation.RealReductive.TwistedPseudoCoefficientStatement`, namespace
`Langlands.RealReductive`. The module states one proposition,
`TwistedPseudoCoefficientStatement n`, and does not prove it. It is the item S11.5 of the
design note `notes/representation/real-reductive-groups-design.md` (WP11). Its data and
vocabulary are those of `TwistedEulerPoincareValueStatement` (S11.4), together with the
twisted traces `HasTrace` of `Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs` and the
Lefschetz identity of `TwistedEulerPoincareFunctionStatement`.

## Statement

The data `σ, J, θ = σ.inverseUnits, R, dθ, κ, F, ξ, (ρF, dF), θ_F, θ_FK` are as in
`TwistedEulerPoincareValueStatement`. In particular, `F` is irreducible of highest weight
`(κ, -w₀κ)`, extended by `θ_F` with `θ_F² = 1`. In addition:

- `μG` is a Haar measure on `GL_n(ℂ)`;
- `φ : GL_n(ℂ) → ℂ` satisfies the identity of the Lefschetz functions. For every admissible
  Hilbert representation `V` whose Harish-Chandra module `(ρK, dρ)` has finite length, every
  bounded `I` with `I V(g) = V(θ g) I` and `I² = 1`, and its restriction `IK`, there is `e`
  with `ep(θ, V ⊗ F; IK ⊗ θ_FK) = e` and `tr(V(φ) I) = e` (`HasTrace V.action μG φ I e`);
- `P₀` is a unitary irreducible representation with the infinitesimal character of highest
  weight `wt = (-w₀κ, κ)` (`baseChangeWeight κ`). `V₀` is a Hilbert representation isomorphic
  to it, with Harish-Chandra module `(ρK₀, dρ₀)`, `I₀` an intertwiner of `V₀` with `V₀ ∘ θ`
  with `I₀² = 1`, `IK₀` its restriction, and `e₀ = ep(θ, V₀ ⊗ F; IK₀ ⊗ θ_FK)`.

Then `e₀ ≠ 0`, and the function `φ_{I₀} = e₀⁻¹ φ` satisfies:

1. `tr(V₀(φ_{I₀}) I₀) = 1`;
2. `tr(V(φ_{I₀}) I) = 0` for every Hilbert representation `V` isomorphic to a unitary
   irreducible `P` without the infinitesimal character of `wt`, and every intertwiner `I` of
   `V` with `V ∘ θ` with `I² = 1`;
3. for every admissible `V` of finite length and every intertwiner `I` with `I² = 1`, there is
   `e` with `ep(θ, V ⊗ F; IK ⊗ θ_FK) = e` and `tr(V(φ_{I₀}) I) = e / e₀`.

For an arbitrary `φ` with the identity, clauses (1)–(3) are a statement about twisted traces
only, the trace normalization of `φ` by `e₀`. The identity does not make `φ` smooth: changing
`φ` on a Haar-null set, for instance at one point, changes no `V(φ)`. When `φ` is moreover
smooth, compactly supported and bi-`K`-finite, as the Lefschetz functions of
`TwistedEulerPoincareFunctionStatement` are, `φ_{I₀}` is a twisted pseudo-coefficient of
`(π_κ, I₀)` in Clozel's sense (3.16). Clause (2) then gives the vanishing for all unitary
irreducible representations other than `π_κ`, not only for the tempered ones: `π_κ` is the
unitary irreducible representation with the infinitesimal character of `wt`, unique up to
equivalence (`ComplexRegularUnitaryStatement`). The design note (S11.5) states the result in
this form: any `φ` with the identity, in particular a Lefschetz function for `μG`. By
`TwistedEulerPoincareValueStatement`, `e₀ = ±2^n`, and replacing `I₀` by `-I₀` changes the
sign of `e₀`: `φ_{-I₀} = -φ_{I₀}` for a fixed `φ`. Clause (3) shows that the normalized
traces `tr(V(φ_{I₀}) I)` are quotients of twisted Euler–Poincaré numbers. Both numbers
change sign with `θ_F`, so the quotients do not depend on the choice of `θ_F`. The function
`φ_{I₀}` itself depends on the chosen `φ` (design note, S11.5).

## Sources

- Clozel, *Représentations galoisiennes associées aux représentations automorphes
  autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), (3.16), printed p. 113: a twisted
  pseudo-coefficient of `π` for `θ` is a function `φ` with `trace(π(φ) I_θ) = 1` and
  `trace(ρ(φ) I_θ) = 0` for every tempered `θ`-stable `ρ` different from `π`, the
  intertwiners normalized by `I_θ² = 1`. Proposition 3.6 and its proof (printed p. 114): for
  `I_θ` with `(I_θ)² = 1` there is such a `φ ∈ C_c^∞(G, K)`. The proof uses
  `ep(θ, π ⊗ ξ) ≠ 0` (Proposition 3.5) and `ep(θ, ρ ⊗ ξ) = 0` for every tempered `ρ ≠ π`
  ((3.17), from the classification of tempered representations with cohomology and
  Wigner's lemma). It then deduces the proposition from Proposition 3.7 (printed p. 114), a
  function whose twisted traces are the numbers `ep(θ, ρ ⊗ ξ)`, divided by `ep(θ, π ⊗ ξ)`.
  Proposition 3.7 gives this unnormalized trace identity for the irreducible tempered
  `θ`-stable representations. The proposition here instead assumes the identity for every
  admissible representation of finite length with an intertwiner of square one, which is the
  form of the Lefschetz identity in `TwistedEulerPoincareFunctionStatement`.
- The inputs of the derivation are the propositions `TwistedEulerPoincareValueStatement`
  (S11.4, whose sources are Clozel 1991, Proposition 3.5, and Borel–Wallach 2000, I.4.2) and
  `ComplexRegularUnitaryStatement` (S11.2). Wallach, *Real reductive groups I* (1988),
  Theorems 3.4.10 and 3.4.11 (printed pp. 85–86), show that unitary irreducible
  representations are admissible with irreducible Harish-Chandra modules.

## Derivation

- **`e₀ ≠ 0`.** By `TwistedEulerPoincareValueStatement`, applied to `P₀`, `V₀`, `I₀`,
  `e₀ = ±2^n`.
- **Uniqueness of the twisted Euler–Poincaré number.** The operators `T_q` of
  `HasTwistedEulerPoincare` are unique. The map `c ↦ (IK ⊗ θ_FK) ∘ c ∘ Λ^q dθ` preserves
  cocycles and coboundaries, because `IK` and `θ_FK` intertwine the Harish-Chandra modules
  with their twists by `θ`. So `IsTwistedCohomologyOperator` prescribes `T_q` on every class
  (module `Langlands.Representation.RealReductive.Cohomology`). Hence two numbers `e`, `e'` with
  `HasTwistedEulerPoincare … e` and `… e'` for the same data are equal.
- **(1).** `V₀` is isomorphic to the unitary irreducible `P₀`. So it is admissible, and its
  Harish-Chandra module is irreducible, in particular of finite length (Wallach 1988, 3.4.10,
  3.4.11). The identity of `φ` gives `e'` with `ep(θ, V₀ ⊗ F; IK₀ ⊗ θ_FK) = e'` and
  `tr(V₀(φ) I₀) = e'`; by uniqueness `e' = e₀`. Multiplying the function by `e₀⁻¹`
  multiplies the integrated operator and its trace by `e₀⁻¹`, so `tr(V₀(φ_{I₀}) I₀) = 1`.
- **(2).** Such a `V` is again admissible with irreducible Harish-Chandra module `(ρK, dρ)`.
  `I` preserves the smooth `K`-finite vectors, because `θ(K) = K`. The identity of `φ` gives
  `e` with `ep(θ, V ⊗ F; IK ⊗ θ_FK) = e` and `tr(V(φ) I) = e`, and
  `TwistedEulerPoincareValueStatement` (second case) gives `e = 0`. Scaling by `e₀⁻¹` gives
  the twisted trace `0`.
- **(3).** The identity of `φ` gives `e` with `tr(V(φ) I) = e`, and scaling by `e₀⁻¹` gives
  `tr(V(φ_{I₀}) I) = e / e₀`.

## Use

The derivations of `Langlands.Shimura.ClozelRealPlace.NoncompactPlacePair` and
`CompactPlacePair` (design note, §5.5–5.6) do not use S11.5. At the place of signature
`(p, q)` the witness is `φ = ε (-1)^{pq} 2^{-n} φ^EP`, a multiple of a Lefschetz function
`φ^EP`, with the scalar fixed by explicit orbital integrals and the sign `ε` by the coefficient
trace (`UnitaryEulerPoincareAssociationStatement`, S11.7). S11.5 identifies it, for the
choices made there, with the twisted pseudo-coefficient `φ_{I₀}` of `(π_κ, I₀)` for the
intertwiner `I₀ = ±I` with `ep(θ, π_κ ⊗ F; I₀, θ_F) = ε (-1)^{pq} 2^n`. That is Clozel's
normalization (3.16). The noncompact place has `(p, q) = (n-1, 1)`, so the factor is
`(-1)^{n-1}`; the compact place has `(p, q) = (n, 0)`, so the factor is `1`.
