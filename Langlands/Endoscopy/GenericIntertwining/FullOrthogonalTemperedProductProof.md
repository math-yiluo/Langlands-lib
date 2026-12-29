# Proof of the `O_{2m+2}` tempered product statement (flags without wing)

The theorem `fullOrthogonalTemperedProduct` proves `FullOrthogonalTemperedProductStatement`,
the specialization of AGIKMS, Proposition 1.7.2 (Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, arXiv:2410.13504v3), to the full orthogonal group
`ClassicalTits.Even.fullPoints m d` over a p-adic field. The initial flag
has no wing, and the twist `π_{s₀}` has a tempered Levi parameter.
The statement assumes multiplicativity of Arthur's normalized same-Levi
family `Rπ` on the parabolics with the given Levi. It uses
`SameLeviFamily.normalizedValue` for both families at `s₀`.

The direct normalized operator for `t` equals the composite of the operators
for `r` and `s`, followed by the identification of induced spaces given by
`q.p.cast π_{s₀}`. The key point is that the product formula needs the
central character only at the Tits defect `x`. This allows the proof to
handle a split residual orthogonal plane.

## Proof of `fullOrthogonalTemperedProduct_of_inputs`

1. Apply the full block clause of `EvenLeviScalarStatement` to `π_{s₀}`.
   The realization `h`, path `P`, block pairs `J.pair` with continuity
   `J.cont`, and discriminant splitting `J.splitting` for the root `ζ`
   yield a parameter `J₀` with the same pairs and splitting.
   For a split central cocharacter `y`, the action of `π_{s₀}` at `y(-1)`
   is scalar multiplication by `J₀.torus y.val`, subject to the restriction
   in the next step.
2. When `f₁.wing = none ∧ f₁.cuts.last = m ∧ IsSquare d.val`, the scalar
   identity requires a zero last coordinate. In this case `fullLevel f₁ ρ`
   is extended and the hypothesis `hfull` supplies both full relative
   conditions. By `ClassicalWeight.Realizes.defect_eq`, `x.val` is
   `defect .even w w'`. Now `EvenExtendedDefectStatement` gives
   `x.val (Fin.last m) = 0`. Thus `x` satisfies the restriction in every case.
3. Apply the scalar identity at `x`. The element `Frame.eval h x (-1)`
   squares to the identity, so all its integer block valuations vanish.
   The lemma `unramifiedTwist_eval_neg_one` from `ArthurCorrectionProductInputs`
   identifies the actions of `π_{s₀}` and `π` there. This supplies the
   central identity for `π` required by `FullOrthogonalArthurDefectProductStatement`.
4. The factors `J.factors R C.e C.ε C.system C.μ C.Φ` agree with those
   of `J₀`. After unpacking both parameters and substituting the equalities
   of pairs and splittings, the two expressions coincide by proof irrelevance
   for continuity. Apply the defect product formula with `J₀` and rewrite
   the three factors of the goal using this equality.

Finally `fullOrthogonalTemperedProduct` applies the reduction to `evenLeviScalar`,
`evenExtendedDefect` and `fullOrthogonalArthurDefectProduct`.
