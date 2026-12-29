# Products of Arthur's normalized Weyl operators on quasi-split `SO_{2m+2}`

The module `Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalArthurCorrectionProductProof`
proves

```lean
theorem evenOrthogonalArthurCorrectionProduct :
    EvenOrthogonalArthurCorrectionProductStatement.{u, v, w, y}
```

This is Proposition 1.7.2 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, on the p-adic matrix model `EvenOrthogonal.MatrixModel.points m d` of
quasi-split `SO_{2m+2}`, in the form of
[`EvenOrthogonalArthurCorrectionProductStatement`](EvenOrthogonalArthurCorrectionProductStatement.md).
It uses Tits corrections and Arthur's normalized same-Levi operators at `s₀`, assuming
multiplicativity of those operators on `P(M)` at `s₀`.

The two same-Levi identities used in the argument of AGIKMS v3, §A.6, are
multiplicativity and compatibility with conjugation. The lemma
`evenOrthogonalArthurCorrectionProduct_of_normalizedConjugation` uses the former as a
hypothesis of the target and takes the latter as an additional input. The final theorem
supplies that input with
[`evenOrthogonalNormalizedConjugation`](EvenOrthogonalNormalizedConjugationProof.md).

## Application of `classicalProduct`

Write `std e = EvenOrthogonal.MatrixModel.standardParabolic F e`, `D = std f₁`,
`D' = std f₂`, `D'' = std f₃`, `M = D.M`, `S₁ = parabolicsWithLevi std M` and
`π_{s₀} = unramifiedTwist π (evenOrthogonalBlockValuation F f₁) q_F s₀`, where `q_F`
is the residue cardinality of `F`. Set `E = baseExtension F`. The proof uses
`PadicClassical.baseAlgebra F F.Carrier` to make `F.Carrier` an `E.field`-algebra.
It gives `L` the `E.field`-algebra structure in the statement, by composing
`algebraMap E.field F.Carrier` with `algebraMap F.Carrier L`.

The proof applies [`classicalProduct`](ClassicalProductProof.md) at the universes
`u, v, w, u, y` to the constants `C.e`, `C.ε`, `C.system`, `C.μ`, `C.w`, `C.neg`, `C.Φ`,
the extension `E` and character `ψ`; the levels `Even.level fᵢ ρ`, form, signed
permutations, paths, realization hypotheses and parameter `J`; the field `L`, group
`EvenOrthogonal.MatrixModel.points m d`, frame `Even.frame m d ρ hρ`, realization `h`
and correction `q`; and the representation `π_{s₀}` with the normalized values
`Rπ`, `Rπ'` of the statement. Its conclusion uses the same scalars
`B = J.factors R C.e C.ε C.system C.μ C.Φ` and the same identification
`D''.map (q.p.cast π_{s₀})` as the target. The three remaining inputs are as follows.

### Central character of the twist

For a split central cocharacter `y`, the square of `Frame.eval h y (-1)` is `1`,
since `Frame.eval h y` is a homomorphism on units. The block valuation of this element
is zero because the target of the valuation is torsion-free. Thus the unramified
character is `1` there, and
[`unramifiedTwist_eval_neg_one`](ArthurCorrectionProductInputs.md) identifies the action
of `π_{s₀}` there with that of `π`. The central-character hypothesis for `π` then
supplies the corresponding one for `π_{s₀}`.

### Multiplicativity

The required same-Levi equality is the instance of `Rπ.MultiplicativeOn S₁` at
`D.toLevi`, `r.pullback` and `t.pullback`, in that order. The proof applies
[`ArthurNormalization.arrow_parabolics`](PadicArthurInversionsProof.md) to `r` for
the first two memberships in `S₁` and to `t` for the third. The conjugating elements
in these memberships are respectively `1`, `r̃⁻¹` and `t̃⁻¹`.

### Conjugation

`EvenOrthogonalNormalizedConjugationStatement` at the flags `f₁`, `f₂`, with the
measure `μF`, conventions `N`, splitting data `L`, `ρ`, `hρ`, weight data `wt`,
`pair`, `cont`, signed permutation `w`, lift `r`, compact subgroup `K`,
representation `π`, families `Jπ`, `Jπ'` and parameter `s₀` gives
`SameLeviFamily.Conjugates r Rπ Rπ'`. Its normalized values are definitionally the
ones in the target, including the transport of the weight data for `Rπ'`.

The conjugation hypotheses are supplied by the target, except for the split-centre
equivalence `w.act z ∈ (Even.level f₂ ρ).splitCenter ↔ z ∈ (Even.level f₁ ρ).splitCenter`.
For that equivalence, [`ClassicalWeight.center_iff`](ClassicalWeightPathProof.md) uses
the relative-position hypothesis, injectivity of `w.act` from its left inverse
`Signed.inverse_act_act`, and invariance of the dot product `Signed.dotProduct_act`.
Finally the proof specializes `Conjugates` to the transports
`r.transports_pullback : r.Transports r.pullback D'.toLevi` and
`q.p.transports_pullback : r.Transports t.pullback s.pullback`. This gives the
commutation of `L(r̃)` with the same-Levi operator from `r.pullback` to `t.pullback`
on `π_{s₀}`, with transported operator from `D'.toLevi` to `s.pullback` on `r.act π_{s₀}`.
