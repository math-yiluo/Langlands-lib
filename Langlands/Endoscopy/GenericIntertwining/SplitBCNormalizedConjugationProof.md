# Normalized same-Levi operators for `Sp_{2n}` and `SO_{2n+1}` under Tits conjugation

The module `Langlands.Endoscopy.GenericIntertwining.SplitBCNormalizedConjugationProof`
proves

```
splitBCNormalizedConjugation : SplitBCNormalizedConjugationStatement.{u, v, y}
```

the statement of
`Langlands.Endoscopy.GenericIntertwining.SplitBCNormalizedConjugationStatement`.

Let `G = Sp_{2n}(F)` or `SO_{2n+1}(F)` over a p-adic field `F`, with standard parabolics
`P_c = M_c N_c`. Let `x : Lift P_c P_{c'}` have representative `x̃` given by the Tits
matrix of a signed permutation `a`. Assume `a` carries the split central cocharacters
of `BC.level b c` onto those of `BC.level b c'`. Suppose `x̃` lies in a compact open
subgroup `K` with `G = Q.P K` for every `Q ∈ P(M_c)`.

Let `π` be an irreducible admissible representation of `M_c`, and `π_s` its unramified
twists defined by the block valuation. Suppose `J_s` for `π_s` and `J'_s` for `x π_s`
are meromorphic in the compact picture of `K` and realize the same-Levi integrals for
Arthur's measures `splitBCArthurMeasure` on the respective sets of parabolics. Use
the same conventions `C` on both sides. Given weights `wt` and pairs `pair` with
continuous associated finite representations, use the transported data
`i ↦ a.act (wt i)` and `β ↦ pair ((weightTransport a).symm β)` on the target.

For every `s₀`, the two families returned by `SameLeviFamily.normalizedValue` satisfy
`SameLeviFamily.Conjugates x`. In operator notation this gives
`L(x̃) ∘ R_{Q'|Q}(π_{s₀}) = R'_{x̃Q'x̃⁻¹|x̃Qx̃⁻¹}(x π_{s₀}) ∘ L(x̃)`.
When a normalized value exists, `normalizedValue` chooses one and extends it by zero
outside the designated pairs. When none exists, it returns the zero family. The
comparison includes this case and does not assert holomorphy at every parameter.

J. Arthur, *The endoscopic classification of representations: orthogonal and
symplectic groups*, §2.3, (2.3.7)–(2.3.8), gives the normalization. Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3, §A.6, pp. 151–152, use the
interchange of `R` and `ℓ` in the second equality of the proof of Proposition 1.7.2.
That proof also uses Lemma A.6.1 for the cocycle of `ℓ`.

## Proof

The proof applies the group-independent theorem
`SameLeviFamily.conjugates_normalizedValue_of_realizesOn` (module `ConjugateComparison`)
with `S = parabolicsWithLevi std M_c`, `S' = parabolicsWithLevi std M_{c'}`,
`H = splitBCBlockValuation F b c`, and the Borel σ-algebras on the quotients
`WeylQuotient Q.N Q'.N 1` that the statement names. Its hypotheses come from these
results:

- `S'` finite: `splitBC_parabolicsWithLevi_finite` (module `SplitBCParabolicsFinite`).
- Compact open subgroups are cofinal in `M_{c'}`:
  `splitBC_exists_isCompact_openSubgroup_le_levi` (module `SplitBCLeviTopology`).
- `H` is trivial on the Levi components of `Q.P ∩ K` for `Q ∈ S`:
  `parabolicsWithLevi_valuation_projection_eq_one` (module `ProjectionValuationCompact`).
  This needs `continuous_splitBCBlockValuation`, the closedness of the standard
  parabolic subgroups (`SplitBC.closedStatement`), the continuity of their Levi
  projections (`SplitBC.projectionStatement`, both in
  `Langlands.Endoscopy.Classical.SplitBCOpenCellProof`), and the compactness of `K`.
- `x π` is smooth: the smoothness part of `IsAdmissible π`, transported along the
  continuous inverse of the Levi isomorphism `x.levi`.
- Transport preserves membership in `S` and `S'`:
  `Lift.Transports.mem_parabolicsWithLevi_iff`. Every `Q ∈ S` and every `Q₁ ∈ S'` has a
  transported partner, `Lift.push` and `Lift.pull` with `Lift.transports_push` and
  `Lift.transports_pull`.
- Conjugation by `x̃` carries Arthur's measures on `S` to those on `S'`:
  `splitBCArthurMeasureTransport`, the proof of `SplitBCArthurMeasureTransportStatement`
  (module `SplitBCArthurMeasureTransportProof`).
- Arthur's normalizing factors agree on transported pairs:
  `normalizingFactor_frameWeightData_transport` (module `NormalizingFactorTransport`).
  It is applied to the frame `BC.frame F b n`, whose reading map is a faithful
  homomorphism by `splitBC_read_injective`, `splitBC_read_one` and `splitBC_read_mul`
  (module `SplitBCParabolicsFinite`). The signed permutation `a` is valid for the kind
  `BC.kind b`, which is checked by cases on `b`.

The proof uses the axioms `propext`, `Classical.choice` and `Quot.sound`.
