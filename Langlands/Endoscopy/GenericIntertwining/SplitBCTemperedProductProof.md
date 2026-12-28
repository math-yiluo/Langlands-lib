# Proof of the tempered product statement for split `Sp_{2n}` and `SO_{2n+1}`

The module `Langlands.Endoscopy.GenericIntertwining.SplitBCTemperedProductProof` proves
`SplitBCTemperedProductStatement`, the specialization of Proposition 1.7.2 of AGIKMS v3 (Atobe, Gan, Ichino,
Kaletha, Mínguez, Shin, arXiv:2410.13504v3) on the matrix models of `Sp_{2n}` and
`SO_{2n+1}` over a p-adic field, at an unramified twist `π_{s₀}` with a tempered Levi
parameter, for Arthur's normalized same-Levi operators and with their multiplicativity on
the parabolics with Levi `M₁` as a hypothesis of the statement.

The module contains two theorems.

- `splitBCTemperedProduct_of_inputs` shows that `SplitBCBlockParameterStatement` and
  `SplitBCArthurCorrectionProductStatement` together imply `SplitBCTemperedProductStatement`.
- `splitBCTemperedProduct` is this implication applied to `splitBCBlockParameter` (module
  `SplitBCBlockParameterProof`) and `splitBCArthurCorrectionProduct`, the proofs of the two
  inputs.

## Proof of `splitBCTemperedProduct_of_inputs`

All binders of the target are introduced. The algebra structure
`PadicClassical.baseAlgebra F F.Carrier` that the target fixes with `letI` is reintroduced
with `let`.

1. The twist `π_{s₀}` is irreducible because `π` is
   (`Langlands.FiniteRepresentation.SplitDegree.isIrreducible_twist`).
   `SplitBCBlockParameterStatement` is applied at `π_{s₀}`, whose Levi parameter is tempered
   by hypothesis. Its other inputs are the path `P` (with `P.P₁` from
   `ClassicalWeight.Realizes.first`), the pairs `J.pair` of the given parameter, the
   hypothesis `BlockPairs (BC.level b c₁) X J.pair` and the continuity `J.cont`. It returns a
   parameter `J₀` with `J₀.splitting = .split` and the same pairs. It also gives the central
   identity for `π_{s₀}`. For the realization `h` and every element `y` of the split centre,
   `π_{s₀}(y(-1))` acts by the scalar `J₀.torus y`. The target assumes
   `J.splitting = .split`, so the splittings of `J` and `J₀` agree.
2. The lemma `unramifiedTwist_eval_neg_one` from `ArthurCorrectionProductInputs` gives
   `π_{s₀}(y(-1)) = π(y(-1))` on every vector. Indeed, `y(-1)` squares to the identity, so
   its image under the integer block valuation vanishes. Rewriting the central identity
   with this lemma gives the required scalar action for `π` itself.
3. `PadicClassical.Parameter.factors` reads only the pairs, their continuity proofs and the
   splitting of a parameter. Both `J` and `J₀` are destructured and the equalities of their
   pairs and splittings are substituted. The factors of `J` and `J₀` are then equal by `rfl`.
4. Apply `SplitBCArthurCorrectionProductStatement` with `J₀`, the central identity for
   `π` and the other data of the target. Unfolding `B` and rewriting the factors using step 3
   identifies the target with the conclusion of this application.

## Proof of `splitBCTemperedProduct`

Apply `splitBCTemperedProduct_of_inputs` to `splitBCBlockParameter` and
`splitBCArthurCorrectionProduct` at the universes of the statement.
