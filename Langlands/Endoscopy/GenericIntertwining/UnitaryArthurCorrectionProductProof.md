# Products of Arthur's normalized Weyl operators on quasi-split unitary groups

The module `Langlands.Endoscopy.GenericIntertwining.UnitaryArthurCorrectionProductProof`
proves

```
unitaryArthurCorrectionProduct : UnitaryArthurCorrectionProductStatement.{u, v, w, y}
```

This is Proposition 1.7.2 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, in the form of
[`UnitaryArthurCorrectionProductStatement`](UnitaryArthurCorrectionProductStatement.md)
(quasi-split unitary groups of a quadratic extension `E₀/F` of p-adic fields, Tits
corrections, Arthur's normalized same-Levi operators at `s₀`, their multiplicativity on
`P(M)` as a hypothesis).

Following AGIKMS v3, §A.6, the proof uses multiplicativity and compatibility with
conjugation by a Tits lift in `K` at the same parameter. The lemma
`unitaryArthurCorrectionProduct_of_normalizedConjugation` reduces the product formula
to this compatibility. The final theorem applies the lemma to
[`unitaryNormalizedConjugation`](UnitaryNormalizedConjugationProof.md).

## The reduction to `classicalProduct`

Write `std d = QuasiSplitUnitary.standardParabolic F E₀ b d`, `D = std c₁`,
`D' = std c₂`, `D'' = std c₃`, `M = D.M`, `S₁ = parabolicsWithLevi std M` and
`π_{s₀} = unramifiedTwist π (unitaryBlockValuation F E₀ b c₁) q_{E₀} s₀`.
Here `q_{E₀}` is the residue cardinality of `E₀`. The proof uses
`PadicClassical.baseAlgebra F F.Carrier` to view `F.Carrier` as an algebra over
`(baseExtension F).field`. Composing with the map from `F.Carrier` to `E₀.Carrier`
gives the algebra structure on `E₀.Carrier` over the same base as in the statement.
The proof applies [`classicalProduct`](ClassicalProductProof.md) to the following data.

- the constants `C.e`, `C.ε`, `C.system`, `C.μ`, `C.w`, `C.neg`, `C.Φ`, the extension
  `baseExtension F` and the character `ψ`
- the levels `Unitary.level b cᵢ` of kind `.linear` in `SplitBC.size b n` coordinates,
  the form, the signed permutations `w`, `w'`, the paths with their two `Realizes`
  proofs and the parameter `J`
- the field `E₀.Carrier`, the group `QuasiSplitUnitary.points F E₀ b n`, the frame
  `Unitary.frame F E₀ b n`, the realization `h` and the Tits correction `q`
- the representation `π_{s₀}` and the normalized values `Rπ`, `Rπ'` of the statement

The conclusion of `classicalProduct` is then the conclusion of the statement, with the
same scalars `B = J.factors R C.e C.ε C.system C.μ C.Φ`. Its three hypotheses are
obtained as follows.

### Central character of the twist

`classicalProduct` needs the central hypothesis for `π_{s₀}`. We deduce it from the
hypothesis for `π`. The element `e = Frame.eval h y (-1)` satisfies `e² = 1`, since `Frame.eval h y` is
a homomorphism on units. For a homomorphism `H : M →* Multiplicative (ι → ℤ)`, `H e` then
satisfies `2 • toAdd (H e) = 0` in the torsion-free group `ι → ℤ`, so `H e = 1` and the
character `m ↦ q^{-Σ sᵢ H(m)ᵢ}` takes the value `1` at `e`. This is
`unramifiedCharacter_eq_one_of_sq_eq_one` in
[`ArthurCorrectionProductInputs`](ArthurCorrectionProductInputs.md). Its consequence
`unramifiedTwist_eval_neg_one` gives `π_{s₀}(e) = π(e)`.

### Multiplicativity

The same-Levi identity `Rπ_{t̃⁻¹D''t̃ | r̃⁻¹D'r̃} ∘ Rπ_{r̃⁻¹D'r̃ | D} = Rπ_{t̃⁻¹D''t̃ | D}` is
the hypothesis `Rπ.MultiplicativeOn S₁` at `D.toLevi`, `r.pullback` and `t.pullback`.
These lie in `S₁` by `ArthurNormalization.arrow_parabolics` (module
`Langlands.Endoscopy.GenericIntertwining.PadicArthurInversionsProof`). For a Weyl lift
`x : Lift (std i) (std j)`, both `(std i).toLevi` and `x.pullback` lie in
`parabolicsWithLevi std (std i).M`, conjugating `std i` by `1` and `std j` by `x̃⁻¹`.
It is applied to `r` (with `j = c₂`) and to `t` (with `j = c₃`).

### Conjugation

`UnitaryNormalizedConjugationStatement` at the fields `F`, `E₀`, the family `b`, the cuts
`c₁, c₂`, the measure `μF`, the conventions `N`, the data `wt`, `pair`, `cont`, the
signed permutation `a := w`, the lift `x := r`, the subgroup `K`, the representation `π`,
the families `Jπ`, `Jπ'` and the parameter `s₀` gives
`SameLeviFamily.Conjugates r Rπ Rπ'`. Its normalized values are the `Rπ` and
`Rπ'` of the statement. Its hypotheses are hypotheses of the statement (`w.valid .linear`,
the Tits reading of `r.rep`, compactness and openness of `K`, `r.rep ∈ K`, the Iwasawa
decompositions, admissibility and irreducibility of `π`, and the meromorphy and
realization of `Jπ`, `Jπ'`), except the transport of split central cocharacters
`w.act z ∈ (Unitary.level b c₂).splitCenter ↔ z ∈ (Unitary.level b c₁).splitCenter`.
That is `ClassicalWeight.center_iff` (module
`Langlands.Endoscopy.GenericIntertwining.ClassicalWeightPathProof`) applied to
`(Unitary.level b c₁).Relative (Unitary.level b c₂) w`, to the injectivity of `w.act`
(a left inverse is `w.inverse.act`, `Signed.inverse_act_act`) and to the invariance of
the dot product (`Signed.dotProduct_act`). Specializing `Conjugates` to the transports
`r.transports_pullback : r.Transports r.pullback D'.toLevi` and
`q.p.transports_pullback : r.Transports t.pullback s.pullback` gives the second same-Levi
identity of `classicalProduct`,
`L(r̃) ∘ Rπ_{t̃⁻¹D''t̃ | r̃⁻¹D'r̃} = Rπ'_{s̃⁻¹D''s̃ | D'} ∘ L(r̃)`.

`UnitaryNormalizedConjugationStatement` takes the given irreducibility hypothesis on `π`
directly.
