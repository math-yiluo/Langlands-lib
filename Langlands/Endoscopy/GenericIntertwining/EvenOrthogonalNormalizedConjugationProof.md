# Proof of conjugation for Arthur's normalized operators on quasi-split `SO_{2m+2}`

The module proves `EvenOrthogonalNormalizedConjugationStatement`
(`Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalNormalizedConjugationStatement`) as
`evenOrthogonalNormalizedConjugation`. The proof has two steps.

- `evenOrthogonalNormalizedConjugation_of_transport hT` deduces the statement from
  `EvenOrthogonalArthurMeasureTransportStatement`
  (`Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalArthurMeasureStatement`). That statement
  says that conjugation by a Tits-pinned Weyl lift carries Arthur's measures
  `evenOrthogonalArthurMeasure F m d μF Q Q'` to the measures of the conjugate pair.
- `evenOrthogonalNormalizedConjugation` applies it to `evenOrthogonalArthurMeasureTransport`
  (module `Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalArthurMeasureTransportProof`).

## What the operators compare

Let `π` be an irreducible admissible representation of the Levi of `s` over a p-adic
field `F`, and write `π_z` for its unramified twists using the block valuation.
The lift `x` from `s` to `t` reads in the frame over `L` as the Tits matrix of `a`.
The action of `a` identifies the split centres of `Even.level s ρ` and `Even.level t ρ`.
The two meromorphic families `J` and `J'` realize the integrals for `π_z` and
`x.act π_z` with Arthur's measures. Each realization holds on a nonempty open
set of parameters that may depend on the pair of parabolics and the family.
The normalizing factors on the second side use
the weights `a.act (wt i)` and the pairs `pair ((weightTransport a).symm β)`.

For each `z₀`, let `R` and `R'` be the families given by `SameLeviFamily.normalizedValue`
at `π_{z₀}` and `x.act π_{z₀}`. If `x` carries `Q, Q'` to `Q₁, Q₁'`, the conclusion
`SameLeviFamily.Conjugates x R R'` gives

`L(x̃) ∘ R Q Q' = R' Q₁ Q₁' ∘ L(x̃)`,

where the two left translations use the transported parabolics and scalar `1`.
On the first side, `IsNormalizedValue` requires a family holomorphic at `z₀` in
the compact picture. For all pairs in scope it must agree with `r_z⁻¹ J_z`
on an open set dense in a neighbourhood of `z₀`. That open set may omit `z₀`,
so evaluating the two factors separately at `z₀` need not give the value of
the continuation. The same definition applies to `r'` and `J'` on the second
side. On each side `normalizedValue` takes the value of a chosen continuation
at `z₀` on the specified pairs and extends it by zero to all other pairs.
If no witness exists, it returns the zero family.
The comparison thus applies to every `z₀` without asserting holomorphy everywhere.

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, AMS Colloquium Publications 61 (2013), §2.3, p. 82, (2.3.7)–(2.3.8), describes
`J_{P'|P}(π_λ)` by continuation of the integral over `(N_{P'} ∩ N_P) \ N_{P'}` and sets
`R_{P'|P}(π_λ, ψ_λ) = r_{P'|P}(ψ_λ)⁻¹ J_{P'|P}(π_λ)`. Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §A.6, pp. 151–152, move a normalized same-Levi operator past
`ℓ(w₁, π_λ)` in the proof of Proposition 1.7.2. Their `ℓ` is a scalar multiple of left
translation. They use Lemma A.6.1 to combine the two `ℓ` factors.

## Proof of `evenOrthogonalNormalizedConjugation_of_transport`

Write `G = EvenOrthogonal.MatrixModel.points m d`, `std e = standardParabolic F e`,
`M = (std s).M`, `M' = (std t).M`, `S = parabolicsWithLevi std M` and
`S' = parabolicsWithLevi std M'`. The proof applies the general comparison theorem
`SameLeviFamily.conjugates_normalizedValue_of_realizesOn` (module
`Langlands.Endoscopy.GenericIntertwining.ConjugateComparison`) to the lift `x`, the subgroup `K`,
the block valuation `H = evenOrthogonalBlockValuation F s`, Arthur's measures on both sides (on
the Borel σ-algebras of the quotients), and the normalizing factors `r` and `r'` of the
statement. The comparison first conjugates `J` exactly, obtaining `x.conjFamily J`.
Measure transport shows that this conjugate realizes the same integrals as `J'`.
The theorem `SameLeviFamily.normalizedValue_eq_of_realizesOn` then identifies
their normalized values. This argument allows the sets of realization to differ.

The following facts supply the hypotheses of the comparison.

- `S'` is finite: `evenOrthogonal_parabolicsWithLevi_finite F t` (module
  `Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalParabolicsFinite`).
- `x̃ ∈ K`, `K` is open, and `G = Q.P K` for `Q ∈ S`: hypotheses of the statement.
- `H` is trivial on the Levi components of the elements of `Q.P ∩ K` for `Q ∈ S`:
  `parabolicsWithLevi_valuation_projection_eq_one` (module
  `Langlands.Endoscopy.GenericIntertwining.ProjectionValuationCompact`). It needs `K` compact,
  `H` continuous (`continuous_evenOrthogonalBlockValuation`), and each standard parabolic
  closed with continuous Levi projection
  (`EvenOrthogonal.MatrixModel.isClosed_standardParabolic`,
  `EvenOrthogonal.MatrixModel.continuous_standardParabolic_projection`).
- `x π` is smooth: `π` is admissible, hence smooth, and `x π` is `π` composed with the
  continuous isomorphism `x.levi.symm : M' ≃ M` (`isSmooth_comp`).
- `Tempered.EvenLeviTopology.isClosed_levi` shows that `M'` is closed in the locally compact
  non-archimedean group `G`. By `Langlands.Plancherel.StandardIntertwining.compactCofinal`
  in `Langlands.Representation.Plancherel.StandardIntertwiningIntegral`, every open subgroup
  of `M'` therefore contains a compact open subgroup.
- `x` carries `S` onto `S'`: `Lift.Transports.mem_parabolicsWithLevi_iff`, with the conjugates
  `Lift.push` and `Lift.pull` (module `ConjugateComparison`).
- Conjugation by `x̃` carries Arthur's measures on `S` to those on `S'`: the hypothesis `hT`,
  applied to the frame reading of `x̃` as the Tits matrix of `a`.
- The normalizing factors agree on transported pairs, `r z Q Q' = r' z Q₁ Q₁'`:
  `normalizingFactor_frameWeightData_transport` (module
  `Langlands.Endoscopy.GenericIntertwining.NormalizingFactorTransport`). Its inputs are that the
  frame `Even.frame m d ρ hρ` is faithful (`ClassicalTits.Even.Geometry.faithful`), that every
  signed permutation is valid for the even kind (`Signed.valid`), the frame reading of `x̃`, and
  the hypothesis that `a` carries the split central cocharacters of `Even.level s ρ` onto those
  of `Even.level t ρ`.
- The meromorphy and realization hypotheses on `J` and `J'` are those of the statement.

The irreducibility of `π` is not used.
