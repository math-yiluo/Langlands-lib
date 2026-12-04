# The local term of a curve automorphism at one fixed point

The module `Langlands.Correspondence.Laumon.CurveAutomorphismGraphPointLocalTermProof`
(namespace `Langlands.Henniart.Laumon`) imports
`Langlands.Correspondence.Laumon.CurveAutomorphismGraphPointLocalTermProportionalReduction` and
`Langlands.Correspondence.Laumon.CurveEndomorphismGraphPointLocalTermProof`, and proves

- `curveAutomorphismGraphPointLocalTerm`: `CurveAutomorphismGraphPointLocalTermStatement` in the
  universe `u`.

The theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
[Lean source](CurveAutomorphismGraphPointLocalTermProof.lean)

## The statement

Let `ℓ` be a prime, `k` an algebraically closed field of prime characteristic `p ≠ ℓ`, `C` a
proper, smooth and integral curve over `k` (an object of `Over (Spec k)`), and `σ` an automorphism
of `C` over `k` with `σ ≠ 1`. Take the graph correspondence of the unit `𝟙_` of
`Dᵇc(C)⟦ℚ̄_ℓ⟧` along `σ`, with the inverse of the monoidal unit isomorphism `𝟙_ ≅ σ^* 𝟙_` of
`boundedConstructibleUpperStar` as its coefficient map, and any presentation `F` of its fixed
locus. Let `B` be quasi-compact and proper over `k`, `j : B ⟶ F.F` an open and closed immersion,
and `b` the only point of `B`. Then the local term `(traceClass F).localTerm j` is the length of
the local ring `𝒪_{B,b}` over itself, cast to `End 𝟙_` in `Dᵇc(Spec k)⟦ℚ̄_ℓ⟧`. The page
`CurveAutomorphismGraphPointLocalTerm.md` of the statement explains why this length is the
intersection multiplicity of the graph of `σ` and the diagonal at the fixed point, that is, the
multiplicity of the fixed point.

## Proof

The theorem is `curveAutomorphismGraphPointLocalTermProportionalReduction` applied to
`curveEndomorphismGraphPointLocalTermProportional`.

- `curveEndomorphismGraphPointLocalTermProportional` proves
  `CurveEndomorphismGraphPointLocalTermProportionalStatement`: for each point `x` of `C` there is
  an endomorphism `c` of `𝟙_` in `Dᵇc(Spec k)⟦ℚ̄_ℓ⟧` such that, for every endomorphism `h ≠ 1`
  of `C` and every one-point part `B` of the fixed locus of the graph correspondence of `h`
  lying over `x` as above, the local term on `B` is `length 𝒪_{B,b} • c`. The factor depends on
  `ℓ`, `k`, `C` and `x`, not on `h`.
- `curveAutomorphismGraphPointLocalTermProportionalReduction` proves
  `CurveAutomorphismGraphPointLocalTermProportionalReductionStatement`, the implication from
  this proportionality to `CurveAutomorphismGraphPointLocalTermStatement`. It fixes the factor:
  the image `y` of `b` in `C` is a closed point, hence the image of a rational point `x₀`, and the
  constant endomorphism of `C` through `x₀` is not the identity. Its fixed locus is `Spec k`,
  whose local ring has length `1`, and its local term there is `1`
  (`ConstantGraph.localTerm_traceClass_unitGraph_const_eq_one` of
  `Langlands.Correspondence.Laumon.ConstantGraphLocalTerm`, by the contraction criterion of
  weil-conjectures). So `c = 1` at `y`, and the proportionality applied to `σ` gives the stated
  formula.

The page `CurveAutomorphismGraphPointLocalTermProportionalReduction.md` gives the reduction in
detail, and `CurveEndomorphismGraphPointLocalTermProof.md` the proof of the proportionality.

## Relation to the literature

Raynaud's remark after formula (4) in §4 of his 1965 Bourbaki exposé (printed p. 136) derives
Weil's formula from a Lefschetz formula and the interpretation of the values of the Artin
characters of the inertia groups as multiplicities of fixed points. The theorem is the
fixed-point side of this remark for one fixed point at a time, as the page
`CurveAutomorphismGraphPointLocalTerm.md` explains: the local term at an isolated fixed point of
an automorphism `σ ≠ 1` of a curve is the multiplicity of that fixed point. In SGA 5, Exposé III,
(4.12.1) (printed pp. 111–112), the local term at an isolated fixed point is the intersection
multiplicity of the two correspondences times a pairing of the fibres of the coefficient maps,
which is `1` for the graph of `σ` and the diagonal with constant coefficients and their canonical
coefficient maps. SGA 5, Exposé III, works with torsion coefficients (III 1.1, printed p. 76).
The theorem works with `ℚ̄_ℓ` and the trace class of weil-conjectures, and it is not derived from
the torsion formula. The constant endomorphism, whose local term the contraction criterion
computes directly, fixes the normalization of the local terms in the `ℚ̄_ℓ` theory.

## Literature

- M. Raynaud, *Caractéristique d'Euler–Poincaré d'un faisceau et cohomologie des variétés
  abéliennes*, Séminaire Bourbaki, exposé 286 (1965), §4, printed p. 136.
- SGA 5: A. Grothendieck et al., *Cohomologie ℓ-adique et fonctions L*, edited by L. Illusie,
  Lecture Notes in Mathematics 589, Springer (1977); Exposé III, 1.1 (printed p. 76) and 4.12
  (printed pp. 111–112).
