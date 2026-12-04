# Local terms of a curve automorphism are lengths of its fixed scheme

The module `Langlands.Correspondence.Laumon.CurveAutomorphismGraphLocalTermProof` (namespace
`Langlands.Henniart.Laumon`) imports
`Langlands.Correspondence.Laumon.CurveAutomorphismGraphLocalTermPointReductionProof` and
`Langlands.Correspondence.Laumon.CurveAutomorphismGraphPointLocalTermProof`, and proves

- `curveAutomorphismGraphLocalTerm`: `CurveAutomorphismGraphLocalTermStatement` in the
  universe `u`.

The theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
[Lean source](CurveAutomorphismGraphLocalTermProof.lean)

## The statement

`CurveAutomorphismGraphLocalTermStatement` is stated in
`Langlands.Correspondence.Laumon.CurveAutomorphismGraphLocalTerm`. Let `ℓ` be a prime, `k` an
algebraically closed field of prime characteristic `p ≠ ℓ`, `C` a proper, smooth and integral
curve over `k` (an object of `Over (Spec k)`), and `σ` an automorphism of `C` over `k` with
`σ ≠ 1`. Take the graph correspondence of the unit `𝟙_` of `Dᵇc(C)⟦ℚ̄_ℓ⟧` along `σ`, with the
inverse of the monoidal unit isomorphism `𝟙_ ≅ σ^* 𝟙_` of `boundedConstructibleUpperStar` as
its coefficient map, and any presentation `F` of its fixed locus. Let `B` be quasi-compact and
proper over `k`, and `j : B ⟶ F.F` an open and closed immersion. Then the local term
`(traceClass F).localTerm j` is `Σᶠ_{b ∈ B} length_{𝒪_{B,b}} 𝒪_{B,b}`, each length read in `ℕ`
by `ENat.toNat` and the sum cast to `End 𝟙_` in `Dᵇc(Spec k)⟦ℚ̄_ℓ⟧`. The page
`CurveAutomorphismGraphLocalTerm.md` of the statement explains why these lengths are the
intersection multiplicities of the graph of `σ` and the diagonal, that is, the multiplicities of
the fixed points.

## Proof

The theorem is `curveAutomorphismGraphLocalTermPointReduction` applied to
`curveAutomorphismGraphPointLocalTerm`.

- `curveAutomorphismGraphPointLocalTerm`
  (`Langlands.Correspondence.Laumon.CurveAutomorphismGraphPointLocalTermProof`) proves
  `CurveAutomorphismGraphPointLocalTermStatement`, the case where `B` has a single point `b`:
  the local term on `B` is the length of `𝒪_{B,b}`.
- `curveAutomorphismGraphLocalTermPointReduction`
  (`Langlands.Correspondence.Laumon.CurveAutomorphismGraphLocalTermPointReductionProof`) proves
  `CurveAutomorphismGraphLocalTermPointReductionStatement`, the implication from the one-point
  case to `CurveAutomorphismGraphLocalTermStatement`. The points of `B` are fixed points of `σ`
  of nonzero multiplicity, finitely many and closed, so `B` is the disjoint union of its
  one-point open and closed subschemes `B_b`. The local term on `B` is the sum of the local terms
  on the `B_b` (`localTerm_eq_sum_localTerm_singletonOpens` of
  `Langlands.Correspondence.Laumon.LocalTermDecomposition`), and the local ring of `B_b` at its
  point has the same length as `𝒪_{B,b}`, both being the fixed-point multiplicity of `σ` there
  (`length_stalk_eq_fixedPointMultiplicity` of `Langlands.Correspondence.Laumon.CurveFixedPoints`).

The pages `CurveAutomorphismGraphPointLocalTermProof.md` and
`CurveAutomorphismGraphLocalTermPointReductionProof.md` give the two steps in detail.

## Relation to the literature

Raynaud's remark after formula (4) in §4 of his 1965 Bourbaki exposé (printed p. 136) derives
Weil's formula from a Lefschetz formula and the interpretation of the values of the Artin
characters of the inertia groups as multiplicities of fixed points. The theorem is the
fixed-point side of this remark: the local term of the Lefschetz–Verdier trace class of the graph
of `σ ≠ 1` on an open and closed part of the fixed locus is the number of fixed points in that
part, counted with multiplicity. In SGA 5, Exposé III, (4.12.1) (printed pp. 111–112), the local
term at an isolated fixed point is the intersection multiplicity of the two correspondences times
a pairing of the fibres of the coefficient maps, which is `1` for the graph of `σ` and the
diagonal with constant coefficients and their canonical coefficient maps. SGA 5, Exposé III,
works with torsion coefficients (III 1.1, printed p. 76); the theorem works with `ℚ̄_ℓ` and the
trace class of weil-conjectures, and it is not derived from the torsion formula.

## Literature

- M. Raynaud, *Caractéristique d'Euler–Poincaré d'un faisceau et cohomologie des variétés
  abéliennes*, Séminaire Bourbaki, exposé 286 (1965), §4, printed p. 136.
- SGA 5: A. Grothendieck et al., *Cohomologie ℓ-adique et fonctions L*, edited by L. Illusie,
  Lecture Notes in Mathematics 589, Springer (1977); Exposé III, 1.1 (printed p. 76) and 4.12
  (printed pp. 111–112).
