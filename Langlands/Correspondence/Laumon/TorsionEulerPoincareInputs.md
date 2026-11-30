# The finite-coefficient Grothendieck–Ogg–Shafarevich formula from its inputs

`TorsionEulerPoincareStatement` in [`EulerPoincare`](EulerPoincare.md) is the
Grothendieck–Ogg–Shafarevich formula with coefficients in a finite field, in its compact-support
form over a finite field (the form of Raynaud 1965, §3, Théorème 1, p. 133, explained in
"Comparison with Raynaud" below). Let `X` be a proper smooth integral curve over a finite field
`k`, `U ⊆ X` a nonempty open, `Λ` a finite field whose characteristic differs from that of `k`,
and `F` a finite locally constant étale sheaf of `Λ`-modules on `U`. The statement has four
clauses:

1. every `H^i_c(U_k̄, F)` is finite-dimensional over `Λ`;
2. only finitely many of them are nonzero;
3. at every closed point `z ∉ U` there is a completion choice (`PointCompletionChoice`), and the
   Swan conductor `torsionPointSwan Λ U F z` equals `torsionCompletionSwan Λ F c.datum` for
   every completion choice `c` at `z`;
4. `χ_c(U_k̄, F) = rank(F) · χ_c(U_k̄, Λ) - Σ_{z ∉ U} deg(z) · sw_z(F)`, the sum over the closed
   points of `X` outside `U`.

Clauses 1 and 2 are proved in [`TorsionCompactCohomologyFinite`](TorsionCompactCohomologyFinite.md)
for a constructible sheaf `G` on a scheme `Y` locally of finite type over a field `k`, under two
further hypotheses: the structure morphism `Y ⟶ Spec k` has a compactification
(`HasCompactification`), and the coefficient field is finite of characteristic different from
that of `k`. In the setting of `TorsionEulerPoincareStatement` both hold. This module states
clauses 3 and 4 as two propositions and derives `TorsionEulerPoincareStatement` from them. It
does not prove the two propositions, so it does not prove `TorsionEulerPoincareStatement`
outright.

## The statements

The provenance of both statements is *derived*: each is a clause of the published
`TorsionEulerPoincareStatement`, cut out of it with the hypotheses that the clause needs.

### `TorsionCompletionSwanIndependenceStatement`

Let `X` be a smooth curve over a finite field `k` (`SmoothOfRelativeDimension 1`, locally of
finite type, separated, quasi-compact, `X` integral). For every closed point `z` of `X`:

- there is a `PointCompletionChoice X.left z`;
- for every nonempty open `U ⊆ X`, every field `Λ`, every étale sheaf `F` of `Λ`-modules on `U`
  and every two completion choices `c`, `c'` at `z`,
  `torsionCompletionSwan Λ F c.datum = torsionCompletionSwan Λ F c'.datum`.

This is clause 3 for every closed point of a smooth curve, not only for the points outside `U`,
and for every sheaf of modules over a field, not only a finite locally constant one over a finite
field.

**The completion choice.** A `PointCompletionChoice X.left z` consists of

- an affine open `W ∋ z`;
- a maximal ideal `Q` of the integral closure `B` of `Γ(X, W)` in `K(X)^sep` lying over the
  prime of `z`, that is, a place of `K(X)^sep` above `z`;
- a `PlaceCompletionDatum` at `Q`: a finite field `κ`; a ring map `ι₀` from the decomposition
  field `K_Q` of `Q` to `κ((t))` with dense range; a ring map `ι : K(X)^sep → κ((t))^sep` that
  restricts to `ι₀` on `K_Q`; a topological group isomorphism
  `φ : Gal(κ((t))^sep / κ((t))) ≃ Gal(K(X)^sep / K_Q)` with `ι ∘ φ(σ) = σ ∘ ι`; and the
  valuation-centre condition: for `b ∈ B`, the valuation of `ι b` (the unique extension of the
  `t`-adic valuation to `κ((t))^sep`) is at most `1`, and is less than `1` exactly when `b ∈ Q`.

Mathematically, such a choice exists because a place above `z` exists (`B` is integral over
`Γ(X, W)`, so some maximal ideal of `B` lies over the maximal ideal of `z`) and because the
completion of `K_Q` at `Q` is the completion of `K(X)` at `z`. This is a complete discretely
valued field of equal characteristic with finite, hence perfect, residue field `κ(z)`, so it is
`κ(z)((t))` (Serre, *Local Fields*, II §4, Theorem 2, p. 33; this is the Laurent-series step).
The embedding `ι₀` is the completion map. Its extension `ι` to separable closures and the
isomorphism `φ` with the decomposition group come from Serre, *Local Fields*, II §3, Theorem 1
and Corollary 4 (pp. 30–31). The valuation-centre condition says that `ι` induces the place `Q`.
The theorem `placeCompletion` in [`PlaceCompletionProof`](PlaceCompletionProof.md) constructs
all these data for a Dedekind domain `R` whose fraction field has positive characteristic, a
nonzero maximal ideal `p` of `R` with finite residue field, and a maximal ideal of the integral
closure of `R` in a separable closure lying over `p`. Applying it at `z` needs that `Γ(X, W)` is
a Dedekind domain with fraction field `K(X)` and that the prime of `z` is nonzero.

**The value compared.** `torsionCompletionSwan Λ F D` is

`∫_{v > 0} log_{|Λ|} (|M| / |M^{G^v}|) dv`,

where `M` is the local Galois module `torsionBoundaryModule Λ F Q` (the fibre of `F` at the
geometric generic point, as an abelian group with its action of `Gal(K(X)^sep / K_Q)`), `G^v`
is the upper ramification group of `κ((t))` acting on `M` through `φ`, `M^{G^v}` is the set of
fixed points, the cardinalities are `Nat.card` and the logarithm is `Real.logb`. In Lean:

- if `Λ` is infinite, `Nat.card Λ = 0` and `Real.logb 0 x = 0`, so the integrand vanishes and the
  value is `0`;
- if `M` is infinite, `Nat.card M = 0`, the ratio is `0` and `Real.logb b 0 = 0`, so again the
  value is `0`;
- if `Λ` and `M` are finite, `M` is a finite-dimensional `Λ`-vector space (the stalk of a sheaf
  of `Λ`-modules) and `M^{G^v}` a subspace, so `|M| / |M^{G^v}| = |Λ|^{dim_Λ (M / M^{G^v})}` and
  the integrand is `dim_Λ (M / M^{G^v})`.

The statement compares these values for two choices. It holds by transport of structure, which
does not use finiteness: two places above `z` are conjugate under `Gal(K(X)^sep / K(X))`, and two
completion data at one place differ by an isomorphism of complete valued fields, compatible with
the embeddings. Such isomorphisms carry upper ramification groups to upper ramification groups
(Serre, *Local Fields*, IV §3) and induce bijections of the modules `M` that carry the fixed
points of `G^v` to the fixed points of its image. So the integrands agree for every `v`.

**Comparison with Raynaud's Swan conductor.** Raynaud defines the Swan conductor only for
finite modules of `ℓ`-power torsion with `ℓ` different from the residue characteristic `p`, over
a complete discretely valued field with algebraically closed residue field. In §1, p. 130 he
takes a finite Galois extension through which `G` acts on `M`, the projective
`ℤ_ℓ[G]`-module `P_G` with character `a_G − u_G` (Artin minus augmentation, by Swan's theorem),
and sets `α(A) = cl_R Hom_G(P_G, M)`. In §2, p. 131 he applies this to the pullback of the
generic fibre to the completion `K_x` at a point `x`. For `Λ` finite of characteristic `ℓ ≠ p`
and `M` finite, this length equals the integral above:

- here `G = G_0` because the residue field is algebraically closed. Serre, *Local Fields*,
  VI §2, Proposition 2 (p. 100) writes `a_G = Σ_{i ≥ 0} (g_i / g_0) u_i^*`, where `g_i` is the
  order of the ramification group `G_i` and `u_i^*` is the character induced from the
  augmentation character of `G_i`; the term `i = 0` is `u_G`, so
  `a_G − u_G = Σ_{i ≥ 1} (g_i / g_0) u_i^*`. Corollary 1′ (pp. 100–101) is the resulting
  expression `Σ_{i ≥ 0} (g_i / g_0) codim V^{G_i}` of the Artin conductor of a complex
  representation `V`;
- for `i ≥ 1` the group `G_i` is a `p`-group and `ℓ ≠ p`, so the average `e_i` over `G_i` is an
  idempotent of `ℤ_ℓ[G_i]`. The induced module `ℤ_ℓ[G] ⊗_{ℤ_ℓ[G_i]} (1 − e_i) ℤ_ℓ[G_i]` is
  projective with character `u_i^*`, and its `Hom_G` into `M` is `(1 − e_i) M`, of dimension
  `codim M^{G_i}`. Projective `ℤ_ℓ[G]`-modules are determined by their characters, so the
  direct sum of `g_0` copies of `P_G` is the direct sum over `i ≥ 1` of `g_i` copies of these
  induced modules, and `dim_Λ Hom_G(P_G, M) = Σ_{i ≥ 1} (g_i / g_0) codim M^{G_i}`;
- Herbrand's change of numbering (Serre, *Local Fields*, IV §3) turns
  `Σ_{i ≥ 1} (g_i / g_0) codim M^{G_i}` into `∫_0^∞ codim M^{G^v} dv`.

The groups `G^v` with `v > 0` lie in the wild inertia group, which an unramified extension of
the local field does not change, so the value over the finite residue field `κ` is the one over
the algebraic closure used by Raynaud.

### `TorsionEulerPoincareFormulaStatement`

Clause 4 of `TorsionEulerPoincareStatement`, with the same hypotheses: for `X` proper smooth
integral over a finite field `k`, `U ⊆ X` a nonempty open, `Λ` a finite field with
`ringChar Λ ≠ ringChar k` and `F` a finite locally constant étale sheaf of `Λ`-modules on `U`,

`χ_c(U_k̄, F) = rank(F) · χ_c(U_k̄, Λ) - Σ_{z ∉ U} deg(z) · sw_z(F)`,

with `χ_c = torsionCompactEulerCharacteristic` (the alternating sum of the dimensions of
`H^i_c(U_k̄, F)`), `rank = torsionGenericRank`, `Λ = constantTorsionSheaf Λ U`,
`deg(z) = X.hom.degreeOver z` (the degree of the residue field of `z` over `k`) and
`sw_z(F) = torsionPointSwan Λ U F z`.

**Comparison with Raynaud.** Raynaud's Théorème 1 (§3, p. 133, proved in §4, pp. 133–137) is the
formula (2) `χ(C, A) = r(A) χ(C) − Σ_x ε_x(A)` for a constructible sheaf `A` on a complete smooth
curve `C` over an algebraically closed field, with `χ(C) = 2 − 2g`; its forms (2 bis) and
(2 ter) use the ordinary cohomology of the open curve. The statement here is the compact-support
form over a finite field, obtained as follows (see also "Comparison with the sources" in
[`EulerPoincare`](EulerPoincare.md)):

- `X_k̄` is a disjoint union of complete smooth curves, and `U_k̄` of opens in them. On each
  component, apply (2) to the extension by zero `j_!F`. Its local term vanishes at points of `U`,
  and at a point `x ∉ U` it is `rank(F) + sw_x(F)`, because `(j_!F)_x̄ = 0`. So
  `χ_c(U, F) = rank(F) (χ(C) − s) − Σ_{x ∉ U} sw_x(F)`, with `s` the number of points outside
  `U`.
- The same computation for the constant sheaf `Λ` gives `χ_c(U, Λ) = χ(C) − s`. Eliminating
  `χ(C) − s` gives `χ_c(U, F) = rank(F) · χ_c(U, Λ) − Σ_{x ∉ U} sw_x(F)` on each component, and
  summing over the components gives the formula for `U_k̄`.
- A closed point `z` of `X` splits into `deg(z)` points of `X_k̄`. All of them have the Swan
  conductor `sw_z(F)`, because unramified base extension does not change the wild inertia group
  and its upper ramification groups. So the sum over geometric points becomes
  `Σ_{z ∉ U} deg(z) · sw_z(F)`.

`TorsionEulerPoincareInputStatement` is the conjunction of the two statements.

## The derivation

- `torsionPointSwan_eq_torsionCompletionSwan`: under
  `TorsionCompletionSwanIndependenceStatement`, `torsionPointSwan Λ U F z` equals
  `torsionCompletionSwan Λ F c.datum` for every completion choice `c` at `z`. The definition of
  `torsionPointSwan` takes `torsionCompletionSwan` at a chosen completion choice when one exists;
  one exists by the first part of the statement, and the chosen one gives the same value as `c`
  by the second part.
- `torsionEulerPoincareStatement_of_inputs`: `TorsionEulerPoincareStatement` from the two
  statements. A finite locally constant sheaf is constructible
  (`Scheme.IsFiniteLocallyConstantSheaf.isConstructibleSheaf`, from weil-conjectures), so
  `finiteDimensional_torsionCompactCohomology` and
  `finite_support_finrank_torsionCompactCohomology` give clauses 1 and 2. A proper curve over `k`
  is locally of finite type, separated and quasi-compact, so the first statement applies to `X`
  and gives clause 3 through `torsionPointSwan_eq_torsionCompletionSwan`. The second statement is
  clause 4.
- `torsionEulerPoincareStatement_of_inputStatement`: the same from the conjunction.

`#print axioms` of both derivations lists only `propext`, `Classical.choice` and `Quot.sound`.

## Sources

- M. Raynaud, *Caractéristique d'Euler-Poincaré d'un faisceau et cohomologie des variétés
  abéliennes*, Séminaire Bourbaki, exposé 286 (1965): §1, p. 130 (the Swan conductor of a finite
  `ℓ`-torsion Galois module, via the projective module `P_G`); §2, p. 131 (its application at the
  points of the curve); §3, Théorème 1, formulas (2), (2 bis), (2 ter), p. 133; §4, pp. 133–137
  (proof).
- J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979): II §3,
  Theorem 1 and Corollary 4, pp. 30–31 (extension of valuations and completion; decomposition
  groups); II §4, Theorem 2, p. 33 (a complete discrete valuation ring of equal characteristic
  with perfect residue field `κ` is `κ[[T]]`); IV §§1, 3 (ramification groups, upper numbering
  and Herbrand's function); VI §2, Proposition 2 and Corollary 1′, pp. 100–101 (the Artin
  conductor in terms of codimensions of fixed spaces).
