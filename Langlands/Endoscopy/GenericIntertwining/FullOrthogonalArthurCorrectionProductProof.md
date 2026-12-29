# Products of Arthur's normalized Weyl operators on `O_{2m+2}`

The module `Langlands.Endoscopy.GenericIntertwining.FullOrthogonalArthurCorrectionProductProof`
proves

```
fullOrthogonalArthurCorrectionProduct :
  FullOrthogonalArthurCorrectionProductStatement.{u, v, w, y}
```

This is the specialization of Proposition 1.7.2 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, to the full orthogonal group `O_{2m+2}`
(`ClassicalTits.Even.fullPoints m d`), in the form of
[`FullOrthogonalArthurCorrectionProductStatement`](FullOrthogonalArthurCorrectionProductStatement.md)
with Tits corrections. The statement assumes multiplicativity of Arthur's normalized
same-Levi operators at `s₀` on `P(M)`.

Following the product argument of AGIKMS v3, §A.6,
`fullOrthogonalArthurCorrectionProduct_of_normalizedConjugation` reduces the formula
to `classicalProduct` given compatibility of these operators with conjugation by Tits
lifts in `K`. The final theorem supplies this compatibility using
[`fullOrthogonalNormalizedConjugation`](FullOrthogonalNormalizedConjugationProof.md).
Thus the operator for `t` with scalar `B.direct` equals the operator for `r` with
`B.first` followed by the operator for `s` with `B.second` and then the map induced
by `q.p.cast`.

## The reduction to `classicalProduct`

Write `std e = ClassicalTits.Even.fullParabolic hf F e`, `D = std f₁`, `D' = std f₂`,
`D'' = std f₃`, `M = D.M`, `S₁ = parabolicsWithLevi std M` and
`π_{s₀} = unramifiedTwist π (fullOrthogonalBlockValuation hf F f₁) q_F s₀`, with `q_F`
the residue cardinality of `F`. The proof applies
[`classicalProduct`](ClassicalProductProof.md) at the universes `u, v, w, u, y`
with the following data.

- The constants `C.e`, `C.ε`, `C.system`, `C.μ`, `C.w`, `C.neg`, `C.Φ`, the extension
  `baseExtension F` and the character `ψ`.
- The levels `ClassicalTits.Even.fullLevel fᵢ ρ`, the form, the signed transformations
  `w`, `w'`, the paths and their two `Realizes` proofs and the parameter `J`.
- The field `L` of the statement, with the algebra structure of `(baseExtension F).field`
  on `L` given by the composite of `PadicClassical.baseAlgebra F F.Carrier` and the
  algebra map `F.Carrier → L`.
- The group `ClassicalTits.Even.fullPoints m d` with the
  topology of the scope `Langlands.Endoscopy.ClassicalTits.Even.PadicFull` (which gives
  the instances `LocallyCompactSpace` and `NonarchimedeanGroup` required by
  `classicalProduct`), the frame `ClassicalTits.Even.fullFrame m d ρ hρ`, the realization
  `h` and the Tits correction `q`.
- The representation `π_{s₀}` and the normalized values `Rπ`, `Rπ'` of the statement.

The conclusion of `classicalProduct` is then the conclusion of the statement, with the
same scalars `B = J.factors R C.e C.ε C.system C.μ C.Φ`. Its three hypotheses are
obtained as follows.

### Central character of the twist

`classicalProduct` needs the central hypothesis for `π_{s₀}`. The statement gives it
for `π`. The element `e = Frame.eval h y (-1)` satisfies `e² = 1`, since
`Frame.eval h y : (baseExtension F).fieldˣ →* M` is a monoid homomorphism. For a homomorphism
`H : M →* Multiplicative (ι → ℤ)`, `H e` then has `2 • toAdd (H e) = 0` in the
torsion-free group `ι → ℤ`, so `H e = 1` and the unramified character
`m ↦ q^{-Σ sᵢ H(m)ᵢ}` is `1` at `e`. This is the argument of
`unramifiedCharacter_eq_one_of_sq_eq_one` in
[`ArthurCorrectionProductInputs`](ArthurCorrectionProductInputs.md). Its consequence
`unramifiedTwist_eval_neg_one` gives `π_{s₀}(e) = π(e)`, so the hypothesis for `π`
gives the one for `π_{s₀}`.

### Multiplicativity

The same-Levi identity `Rπ_{t̃⁻¹D''t̃ | r̃⁻¹D'r̃} ∘ Rπ_{r̃⁻¹D'r̃ | D} = Rπ_{t̃⁻¹D''t̃ | D}`
is the hypothesis `Rπ.MultiplicativeOn S₁` at `D.toLevi`, `r.pullback` and `t.pullback`.
Applying [`ArthurNormalization.arrow_parabolics`](PadicArthurInversionsProof.md)
to `r` gives membership of the first two in `S₁`, and applying it to `t` gives
membership of the third. Indeed `D` is its own conjugate by `1`, and for a lift
`x : Lift D (std j)` the pullback is the conjugate of `std j` by `x.rep⁻¹`,
with Levi factor `M` by `Lift.levi_iff`.

### Conjugation

`FullOrthogonalNormalizedConjugationStatement` at `hf`, `F`, `m`, `d`, the flags
`s := f₁`, `t := f₂`, the measure `μF`, the conventions `N`, the field `L` with `ρ`,
`hρ`, the data `wt`, `pair`, `cont`, the signed transformation `a := w` and the lift
`x := r`, the subgroup `K`, the representation `π`, the families `Jπ`, `Jπ'` and the
parameter `s₀` gives `SameLeviFamily.Conjugates r Rπ Rπ'`. Its normalized values are
definitionally the `Rπ` and `Rπ'` of the statement. Its hypotheses are hypotheses of the
statement (the Tits reading of `r.rep`, compactness and openness of `K`, `r.rep ∈ K`,
the Iwasawa decompositions on `S₁`, admissibility and irreducibility of `π`, and the
meromorphy and realization hypotheses on `Jπ` and `Jπ'`), except the transport of split
central cocharacters. For this we apply
[`ClassicalWeight.center_iff`](ClassicalWeightPathProof.md) to the hypothesis that
`w` is relative from `fullLevel f₁ ρ` to `fullLevel f₂ ρ`. The map `w.act`
intertwines the Galois actions and carries the positive Levi coroots of the first
level onto those of the second. It is injective by `Signed.inverse_act_act` and
preserves the dot product by `Signed.dotProduct_act`. Thus `w.act z` belongs to the
second split centre exactly when `z` belongs to the first.
Specializing `Conjugates` to the transports
`r.transports_pullback : r.Transports r.pullback D'.toLevi` and
`q.p.transports_pullback : r.Transports t.pullback s.pullback` gives the second
same-Levi identity of `classicalProduct`,
`L(r̃) ∘ Rπ_{t̃⁻¹D''t̃ | r̃⁻¹D'r̃} = Rπ'_{s̃⁻¹D''s̃ | D'} ∘ L(r̃)`.
