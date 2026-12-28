# Products of Arthur's normalized Weyl operators on `Sp_{2n}` and `SO_{2n+1}`

The module `Langlands.Endoscopy.GenericIntertwining.SplitBCArthurCorrectionProductProof`
proves

```lean
theorem splitBCArthurCorrectionProduct : SplitBCArthurCorrectionProductStatement.{u, v, y}
```

This is Proposition 1.7.2 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, in the form of
[`SplitBCArthurCorrectionProductStatement`](SplitBCArthurCorrectionProductStatement.md)
(Tits corrections, Arthur's normalized same-Levi operators at `s₀`, their
multiplicativity on `P(M)` as a hypothesis).

The proof uses the two same-Levi identities in the argument of AGIKMS v3, §A.6.
Multiplicativity at the given parameter is assumed. The lemma
`splitBCArthurCorrectionProduct_of_normalizedConjugation` reduces the product
formula to compatibility with conjugation by Tits lifts in `K`. The theorem
applies this lemma to
[`splitBCNormalizedConjugation`](SplitBCNormalizedConjugationProof.md).

## The reduction to `classicalProduct`

Write `std d = SplitBC.standardParabolic F d`, `D = std c₁`, `D' = std c₂`,
`D'' = std c₃`, `M = D.M`, `S₁ = parabolicsWithLevi std M` and
`π_{s₀} = unramifiedTwist π (splitBCBlockValuation F b c₁) q_F s₀`. The proof applies
[`classicalProduct`](ClassicalProductProof.md) at the universes `u, v, u, u, y` to

- the constants `C.e`, `C.ε`, `C.system`, `C.μ`, `C.w`, `C.neg`, `C.Φ`, the extension
  `baseExtension F` and the character `ψ`
- the levels `BC.level b cᵢ`, the form, the signed permutations `w`, `w'`, the paths and
  their two `Realizes` proofs and the parameter `J`
- the field `F.Carrier` with the algebra `PadicClassical.baseAlgebra F F.Carrier`,
  the group `SplitBC.points b n F.Carrier`, the frame `BC.frame F b n`, the realization
  `h` and the Tits correction `q`
- the representation `π_{s₀}` and the normalized values `Rπ`, `Rπ'` of the statement.

The conclusion of `classicalProduct` is then the conclusion of the statement, with the
same scalars `B = J.factors R C.e C.ε C.system C.μ C.Φ`. Its three hypotheses are
obtained as follows.

### Central character of the twist

`classicalProduct` needs the central hypothesis for `π_{s₀}`. The statement gives it
for `π`. The element `e = Frame.eval h y (-1)` satisfies `e² = 1`, since
`Frame.eval h y` is a homomorphism on units. For a homomorphism
`H : M →* Multiplicative (ι → ℤ)`, `H e` then has `2 • toAdd (H e) = 0` in the
torsion-free group `ι → ℤ`, so `H e = 1` and the character
`m ↦ q^{-Σ sᵢ H(m)ᵢ}` is `1` at `e` (`unramifiedCharacter_eq_one_of_sq_eq_one`). Hence
`π_{s₀}(e) = π(e)` by
[`unramifiedTwist_eval_neg_one`](ArthurCorrectionProductInputs.md), and the
hypothesis for `π` gives the one for `π_{s₀}`.

### Multiplicativity

The same-Levi identity `Rπ_{t̃⁻¹D''t̃ | r̃⁻¹D'r̃} ∘ Rπ_{r̃⁻¹D'r̃ | D} = Rπ_{t̃⁻¹D''t̃ | D}`
is the hypothesis `Rπ.MultiplicativeOn S₁` at `D.toLevi`, `r.pullback` and `t.pullback`.
Applying [`arrow_parabolics`](PadicArthurInversionsProof.md) to `r` gives
membership of `D.toLevi` and `r.pullback` in `S₁`. Applying it to `t` gives
membership of `t.pullback`. The conjugating elements are `1`, `r̃⁻¹` and `t̃⁻¹`,
respectively. For each pullback, `Lift.levi_iff` identifies the conjugated Levi
with `M`.

### Conjugation

`SplitBCNormalizedConjugationStatement` at the cuts `c₁, c₂`, the measure `μF`, the
conventions `N`, the data `wt`, `pair`, `cont`, the signed permutation `a := w` and the
lift `x := r`, the subgroup `K`, the representation `π` and the families `Jπ`, `Jπ'`
gives `SameLeviFamily.Conjugates r Rπ Rπ'`. Its normalized values are the
`Rπ` and `Rπ'` of the statement. Its hypotheses are hypotheses of the statement, except
the transport of split central cocharacters, which is
[`ClassicalWeight.center_iff`](ClassicalWeightPathProof.md) applied to
`(BC.level b c₁).Relative (BC.level b c₂) w`. If `w` is relative from `L` to `M`, then
`w.act z ∈ M.splitCenter ↔ z ∈ L.splitCenter`, because `w.act` intertwines the Galois
actions of `L` and `M` and is injective by `Signed.inverse_act_act`, carries the positive
Levi coroots of `L` onto those of `M`, and preserves the dot product
(`Signed.dotProduct_act`). Specializing `Conjugates` to the transports
`r.transports_pullback : r.Transports r.pullback D'.toLevi` and
`q.p.transports_pullback : r.Transports t.pullback s.pullback` gives the second
same-Levi identity of `classicalProduct`,
`L(r̃) ∘ Rπ_{t̃⁻¹D''t̃ | r̃⁻¹D'r̃} = Rπ'_{s̃⁻¹D''s̃ | D'} ∘ L(r̃)`.
