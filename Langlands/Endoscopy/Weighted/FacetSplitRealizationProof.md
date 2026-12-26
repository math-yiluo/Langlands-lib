# Rational split charts realize the tame transport

Module `Langlands.Endoscopy.Weighted.FacetSplitRealizationProof`.

It proves `Langlands.Endoscopy.Weighted.Facet.SplitRealizationStatement` (module
`Langlands.Endoscopy.Weighted.FacetGeometricPieces`) as the theorem
`Langlands.Endoscopy.Weighted.Facet.splitRealization`.

## The statement

Let `C : Chart R P` be a chart over the local field `F`, normalized by the words `w`
(`C.NormalizedBy w`), which realizes the transport data `t : Transport R k`
(`C.Realizes t`) at a position `v` (`t.Position v`) whose root values have denominators prime
to the residue characteristic `p = ringChar k`. Assume the Waldspurger bound
`WaldspurgerGood N p` with `finrank ℤ D.X ≤ N`. Then every split chart
`S : SplitChart R k` normalized by the same words realizes the same data at `v`
(`S.Realizes t v`): for every tame operator `τ` there are a based root-datum automorphism `ϑ`
of finite order and a geometric point `g` such that `lift ϑ ∘ Ad g` moves the torus points by
the weight `t.weight τ` and acts on the coordinates of the geometric Lie algebra by
`t.act v τ`.

The statement adapts the comparison in the proof of Fintzen, *On the Moy–Prasad filtration*
(JEMS 23, 2021), Theorem 4.1.1, pp. 4048–4050. There the ground field is a maximal unramified
extension, the grading comes from a cyclic action through a based automorphism `ϑ` and
`Ad(λ)`, and the comparison with a split group uses an automorphism `h` of the split model
over `ℤ̄[1/e]` (p. 4050) that rescales the root parametrizations by constants `C_α`. The Library statement uses this tame grading and root rescaling to realize
the *linear* part `t.act v τ` of every tame operator `τ`; the source contains no comparison
for an arithmetic Frobenius. The additional semilinear Frobenius formula of the Library is the
separate identity `Langlands.Endoscopy.Weighted.Facet.Transport.frobenius_eq_act` (module
`Langlands.Endoscopy.Weighted.FacetGeometricPieces`), which is not part of this proof. The
rationality hypothesis `S.Rational` of the statement is not used by the proof.

## The route

The automorphism of the split side is built from the transport weight and then corrected by a
torus point; the torus point exists because the target coefficients (residues times inertia
multipliers) satisfy the same bracket relations as the coefficients by which the automorphism
acts. Both sides
are compared through integral structure constants:

1. **The frame** (module `Langlands.Endoscopy.Weighted.FacetSplitAutomorphism`). The weight
   `t.weight τ` lies in a finite group (`weightImageStatement`, module
   `Langlands.Endoscopy.Weighted.FacetWeightImageProof`), so it has finite order; it moves the roots of `R` by
   `t.index τ` (the field `Transport.root`) and the coroots compatibly
   (`Chart.Realizes.coroot`, module `Langlands.Endoscopy.Weighted.FacetChartCoroots`).
   `LeviCoordinates.exists_frame` turns it into a based automorphism `ϑ` of finite order and
   a point `n` normalizing the torus with `ϑ ∘ σ_n` acting on characters by the weight.
2. **Coefficients** (module `Langlands.Endoscopy.Weighted.FacetSplitCharacter`).
   `lift ϑ ∘ Ad n` carries each root vector `X_a` of `S` to `c₀(a) · X_{ι a}` with
   `c₀(a) ≠ 0`, and the coroot vector of `a` to that of `ι a` (`ι = t.index τ`).
   `SplitChart.realizes_of_relations` shows that `S` realizes `τ` as soon as the target
   coefficients `c(a) = r_a · τ.multiplier (-v(α_a))` (with `r_a` the residue
   `t.residue τ a`) satisfy, for every root triple `α_d = α_a + α_b` with
   `⁅X_a, X_b⁆ = κ X_d` and `⁅X_{ι a}, X_{ι b}⁆ = κ' X_{ι d}`, the relation
   `κ c(d) = c(a) c(b) κ'`, and the analogous relation `κ = c(a) c(b) κ'` for opposite
   roots, with brackets measured against the coroot vectors; the brackets involved must be
   nonzero. Then `f = c / c₀` is multiplicative on root sums and inverse on opposite roots,
   so, `k̄ˣ` being divisible, the root function `α_a ↦ f(a)` extends to a homomorphism
   `X*(T) → k̄ˣ` on the character lattice; this homomorphism is evaluation at a point
   `s ∈ T(k̄)`, so `α_a(s) = f(a)`, and `g = n · s` works.
3. **Common integers** (modules `Langlands.Endoscopy.Weighted.FacetSplitBracket`,
   `FacetSplitChartBracket` and `FacetSplitChartRelations`). Because `C` and `S` are
   normalized by the same words, for every root triple there is one integer `n` with
   `⁅X_a, X_c⁆ = n X_d` on both sides (`exists_bracket_normalized`), and for opposite roots
   one integer `n`, nonzero in both fields, with `⁅X_a, X_c⁆ = n H_a`
   (`exists_bracket_normalized_opposite`), where `H_a` is the toral vector with coordinates
   `χ ↦ ⟨χ, a^∨⟩`.
4. **Residue relations** (module `FacetSplitChartRelations`). On the chart side the Galois
   element realizing `τ` multiplies root vectors by lifts of the residues;
   `Chart.Realizes.residue_triple` and `Chart.Realizes.residue_opposite` reduce the resulting
   identities in the graded pieces to `n r_d = r_a r_b n'` and `n = r_a r_b n'`.
5. **Multipliers.** Write `m_a = τ.multiplier (-v(α_a))`. `TransportGeneration.multiplier_add`
   (module `Langlands.Endoscopy.Weighted.FacetTransportGenerationProof`) makes `τ.multiplier`
   multiplicative in depths whose denominators are prime to `p`, and `τ.multiplier 0 = 1`;
   since `v` is linear this gives `m_d = m_a m_b` for a root triple `α_d = α_a + α_b` and
   `m_a m_b = 1` for opposite roots `α_b = -α_a`. These identities do not involve the
   structure constants. Multiplying the residue relations of step 4 by them preserves the
   relations: `n r_d m_d = (r_a m_a)(r_b m_b) n'` and `n = (r_a m_a)(r_b m_b) n'`. So the
   target coefficients `c(a) = r_a m_a` satisfy the bracket relations required in step 2.
6. **Nonvanishing.** For root triples the brackets are nonzero by
   `SplitChart.raw_lie_ne_zero` (module
   `Langlands.Endoscopy.Weighted.FacetSplitBracketNonzero`), which needs `p ≥ 5`; for
   opposite roots the bracket is `n` times the coroot vector, which is nonzero because
   `n ≠ 0` and `2 ≠ 0` in `k̄`.

## Declarations

- `two_le_finrank_of_add`: a root triple `α_d = α_a + α_b` forces `2 ≤ finrank ℤ D.X`:
  `α_a ≠ α_b` (otherwise `α_d = 2α_a`, which reducedness of the datum excludes) and
  `α_a ≠ -α_b` (otherwise `α_d = 0`), so `α_a, α_b` are linearly independent
  (`RootPairing.IsReduced.linearIndependent`).
- `five_le_of_good`: with a root triple, the Waldspurger bound gives `p ≥ 5`: it gives
  `p ≥ 2 + 2 = 4` from the rank, and `p` is prime.
- `TameOperator.multiplier_ne_zero'`, `TameOperator.multiplier_zero'`: the multipliers are
  nonzero, and the multiplier at depth `0` is `1`.
- `SplitChart.lie_raw_of_root`: a bracket relation between the root vectors `S.root a` of the
  base-changed Lie algebra descends through `Lie.kernelBaseChangeLinearEquiv` to the vectors
  `S.raw a`.
- `SplitChart.corootVector_ne_zero`: if `2 ≠ 0` in `k̄`, the coroot vector of `a` is nonzero,
  since its coordinate at `α_a` is `⟨α_a, a^∨⟩ = 2`.
- `SplitChart.realizes_of_normalized`: the realization, assuming as a hypothesis `hnz` the
  nonvanishing of `⁅S.raw a, S.raw b⁆` on root triples when `p ≥ 5` and opposite brackets are
  nonzero multiples of the coroot vectors (the body of
  `Langlands.Endoscopy.Weighted.Facet.SplitBracketNonzeroStatement` for `S`). For each `τ` it
  obtains the finite order of `t.weight τ` from `weightImageStatement`, the opposite-root and
  triple integers from step 3, and applies `SplitChart.realizes_of_relations` with the
  coefficients `c(a) = r_a · τ.multiplier (-v(α_a))`. The scalars `κ, κ'` of that theorem are
  identified with the common integers by cancelling the nonzero root vectors (or coroot
  vectors), and the two relations follow by `linear_combination` from the residue relations
  of step 4 and the multiplier relations of step 5; for opposite roots
  `τ.multiplier (-v(α_a)) · τ.multiplier (-v(α_b)) = τ.multiplier 0 = 1`.
- `splitRealization`: introduces the binders of the statement and applies
  `SplitChart.realizes_of_normalized`, discharging `hnz` by `SplitChart.raw_lie_ne_zero`.
