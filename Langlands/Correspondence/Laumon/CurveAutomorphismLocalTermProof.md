# The local terms of an automorphism of a curve are the fixed-point multiplicities

The module `Langlands.Correspondence.Laumon.CurveAutomorphismLocalTermProof` (namespace
`Langlands.Henniart.Laumon`) imports
`Langlands.Correspondence.Laumon.CurveAutomorphismLocalTermReduction` and
`Langlands.Correspondence.Laumon.CurveAutomorphismGraphLocalTermProof`, and proves

- `curveAutomorphismLocalTerm`: `CurveAutomorphismLocalTermStatement` in the universe `u`.

The theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
[Lean source](CurveAutomorphismLocalTermProof.lean)

## The statement

`CurveAutomorphismLocalTermStatement` is stated in
`Langlands.Correspondence.Laumon.EulerPoincare`. Let `ℓ` be a prime, `k` an algebraically closed
field of prime characteristic `p ≠ ℓ`, `C` a proper, smooth and integral curve over `k` (an object
of `Over (Spec k)`), and `σ` an automorphism of `C` over `k` with `σ ≠ 1`. Write `i_x(σ)` for
`fixedPointMultiplicity σ x`: at a fixed point `x`, the length of
`𝒪_{C,x} / (σ^♯ a - a : a ∈ 𝒪_{C,x})`, and `0` at a point that `σ` moves. Then

1. the fixed points `x` with `i_x(σ) ≠ 0` form a finite set;
2. `i_x(σ)` is finite at every fixed point `x`;
3. at a closed fixed point `x`, for every `t` generating the maximal ideal of `𝒪_{C,x}`,
   `i_x(σ)` is the length of `𝒪_{C,x} / (σ^♯ t - t)`, that is, `v_x(σ^♯ t - t)`;
4. for every presentation `F` of the fixed locus of the graph correspondence of the unit `𝟙_`
   of `Dᵇc(C)⟦ℚ̄_ℓ⟧` along `σ` (with the inverse of the monoidal unit isomorphism
   `𝟙_ ≅ σ^* 𝟙_` of `boundedConstructibleUpperStar` as coefficient map), the image of `F.ι`
   consists of the fixed points with `i_x(σ) ≠ 0`; and for every `B` quasi-compact and proper
   over `k` and every open and closed immersion `j : B ⟶ F.F`, the local term
   `(traceClass F).localTerm j` is the sum of the `i_x(σ)` (read in `ℕ` by `ENat.toNat`) over
   the image of `B` in `C`, cast to `End 𝟙_` in `Dᵇc(Spec k)⟦ℚ̄_ℓ⟧`.

## Proof

The theorem is `curveAutomorphismLocalTermReduction` applied to `curveAutomorphismGraphLocalTerm`.

- `curveAutomorphismGraphLocalTerm`
  (`Langlands.Correspondence.Laumon.CurveAutomorphismGraphLocalTermProof`) proves
  `CurveAutomorphismGraphLocalTermStatement`: in the situation of clause 4, the local term on `B`
  is the sum over the points `b` of `B` of the lengths of the local rings `𝒪_{B,b}`.
- `curveAutomorphismLocalTermReduction`
  (`Langlands.Correspondence.Laumon.CurveAutomorphismLocalTermReduction`) proves
  `CurveAutomorphismLocalTermReductionStatement`, the implication from
  `CurveAutomorphismGraphLocalTermStatement` to `CurveAutomorphismLocalTermStatement`. Clauses 1
  to 3 and the description of the image of `F.ι` come from the local geometry of fixed points in
  `Langlands.Correspondence.Laumon.CurveFixedPoints`, and do not use the hypothesis. For the
  local term, the hypothesis gives the sum of the lengths of the `𝒪_{B,b}`; the composite of `j`
  and `F.ι` is a closed immersion, hence injective on points, so this sum is a sum over the image
  of `B` in `C`, and termwise the length of `𝒪_{B,b}` is the multiplicity of `σ` at the image of
  `b` (`length_stalk_eq_fixedPointMultiplicity`).

The pages `CurveAutomorphismGraphLocalTermProof.md` and
`CurveAutomorphismLocalTermReduction.md` give the two steps in detail.

## Relation to the literature

Raynaud's remark after formula (4) in §4 of his 1965 Bourbaki exposé (printed p. 136) derives
Weil's formula from a Lefschetz formula and the interpretation of the values of the Artin
characters of the inertia groups as multiplicities of fixed points. The theorem gives the
fixed-point side of this remark: the local term of the Lefschetz–Verdier trace class of the
graph of `σ ≠ 1` on an open and closed part of the fixed locus is the number of fixed points in
that part counted with their multiplicities `i_x(σ)`, and at a closed fixed point `i_x(σ)` is
`v_x(σ^♯ t - t)` for a uniformizer `t`, the formula by which Serre defines `i_G(σ)` (*Local
Fields*, IV §1, p. 62) when `σ` generates a finite group `G` acting on the completed local ring
at `x`. The trace class and its local terms
are those of weil-conjectures, with `ℚ̄_ℓ` coefficients.

## Literature

- M. Raynaud, *Caractéristique d'Euler–Poincaré d'un faisceau et cohomologie des variétés
  abéliennes*, Séminaire Bourbaki, exposé 286 (1965), §4, printed p. 136.
- J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), IV §1, p. 62.
