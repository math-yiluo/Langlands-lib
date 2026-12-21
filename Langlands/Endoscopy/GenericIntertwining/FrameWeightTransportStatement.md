# Transport of the frame weight data along Tits lifts

`FrameWeightTransportStatement` states that conjugation by a Weyl representative carries the
frame weight data of [ClassicalWeightData](ClassicalWeightData.md) for one Levi subgroup to
those of its conjugate. This is the form in which Arthur's normalizing factors are invariant
under conjugation (J. Arthur, *The endoscopic classification of representations: orthogonal
and symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3, (2.3.3) and (2.3.8)).
This file states the theorem and does not prove it.

## Hypotheses

- `A : Frame k n K G` is faithful (`A.Faithful`): `A.read` is injective, sends `1` to `1` and
  is multiplicative.
- `a : Signed n` is valid for the kind `k` (`a.valid k`: no sign changes in the linear case).
- `x : Lift D E` has its representative `x̃ = x.rep` read as the signed permutation matrix
  `matrix k K a`. The Tits lifts of `Frame.lift` have this property (`Frame.read_lift`).
- `a` carries the split central cocharacters of `M̂` onto those of `M̂'`:
  `a.act y ∈ M̂'.splitCenter ↔ y ∈ M̂.splitCenter` for all `y`. This is the `center` field of
  `ClassicalWeight.Transport`.

## Conclusions

1. For all subgroups `L` and `H` of `G`,
   `leviWeights A M̂' (x̃ L x̃⁻¹) (x̃ H x̃⁻¹)` is the image of `leviWeights A M̂ L H` under
   `weightTransport a`. Here `x̃ L x̃⁻¹` is `conjugateSubgroup x.rep L`.
2. If `wt` satisfies `ExponentsMatch A M̂ H q qF ϖ` for a block valuation `H` of `D.M`, then
   `fun i => a.act (wt i)` satisfies `ExponentsMatch A M̂' (H ∘ x.levi⁻¹) q qF ϖ`, where
   `H ∘ x.levi⁻¹ : E.M →* Multiplicative (ι → ℤ)` is the transported block valuation
   `m' ↦ H(x̃⁻¹ m' x̃)`.

## Mathematical justification

Conjugation by `matrix k K a` carries `torus k K y t` to `torus k K (a.act y) t`. In
`Langlands.Endoscopy.Classical.TitsCompatibilityProof` this is
`matrix_mul_torus : matrix k K a * torus k K x t = torus k K (a.act x) t * matrix k K a`. The
matrix of `a` is monomial. Conjugating by it moves the entry `(i, j)` to the pair of rows that
columns `i` and `j` occupy, up to nonzero scalars, and the torus exponent at a column equals the
exponent of `a.act y` at its row. So `NonnegativeOn A (x̃ H x̃⁻¹) (a.act y)` holds exactly when
`NonnegativeOn A H y` does, and `CentralIn A (x̃ L x̃⁻¹) (a.act y)` holds exactly when
`CentralIn A L y` does. A signed permutation valid for `k` permutes the absolute coroots and
preserves the dot product. So `r` passes the filter defining `leviWeights A M̂ L H` exactly when
`a.act r` passes the filter for `leviWeights A M̂' (x̃ L x̃⁻¹) (x̃ H x̃⁻¹)`, and
`weightTransport_restrict` identifies the restrictions. For (2), the value of `y` at `ϖ` in
`D.M`, conjugated by `x̃`, is the value of `a.act y` at `ϖ` in `E.M`. The transported block
valuation takes the same value there, and `a.act (wt i) ⬝ a.act y = wt i ⬝ y`.

## Use

Clause (2) of `ArthurNormalizingFactorStatement` compares normalizing factors at conjugate
parabolic subgroups. It asks for a bijection of dual weights that carries the weights at each
separating `(L, Q ∩ L)` to those at the conjugates, with equivalent pairs and equal exponents.
For the frame weight data `frameWeightData A M̂ wt pair cont` and
`frameWeightData A M̂' (a ∘ wt) pair' cont'`, take `e = weightTransport a`. Conclusion (1)
gives the weights, `blockExponent_weightTransport` gives the exponents, and the equivalence of
`pair' (e β)` with `pair β` is a property of the parameters. Conclusion (2) says that `a ∘ wt`
gives the exponents of the transported family of twists. By `Lift.act_comp_unramifiedTwist`
(module [UnramifiedTwistConjugation](UnramifiedTwistConjugation.md)), that family is
`s ↦ x.act π_s`.
