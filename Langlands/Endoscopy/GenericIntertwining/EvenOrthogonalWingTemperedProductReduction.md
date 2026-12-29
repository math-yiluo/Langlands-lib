# Reduction of the `SO_{2m+2}` tempered product statement (flags with a wing)

The theorem `evenOrthogonalWingTemperedProduct_of_inputs` derives `EvenOrthogonalWingTemperedProductStatement` from `EvenLeviScalarStatement` and `EvenOrthogonalArthurCorrectionProductStatement`. The conclusion is the wing case of AGIKMS v3 (arXiv:2410.13504), Proposition 1.7.2, for an unramified twist `π_{s₀}` with a tempered Levi parameter, assuming multiplicativity of Arthur's same-Levi operators. The third conjunct of the scalar statement supplies a parameter datum with the required central action at minus one. The correction product statement takes that action as a hypothesis.

## Proof

All binders of the target are introduced. The local algebra structures that the target fixes with `letI` are reintroduced with `let`.

1. The flag is `⟨c₀, some a⟩` with `a² = d`. Take the image `ζ` of `a` in the algebraic closure as a root of `d`. The equality `J.splitting = .split` gives `PadicClassical.Splitting.ForDiscriminant d ζ` since the non-square clause is vacuous. The third conjunct of `EvenLeviScalarStatement` then gives `J₀` with the same pairs and splitting as `J` and the central identity for `π_{s₀}`. The universe levels that occur only in the other conjuncts are set to `0`.
2. Apply `unramifiedTwist_eval_neg_one` from `ArthurCorrectionProductInputs` to transfer the central identity to `π`. Indeed, `y(-1)` squares to the identity, so its integer block valuations vanish and the unramified character is trivial there.
3. `PadicClassical.Parameter.factors` reads only the pairs, their continuity proofs and the splitting. Destructure `J` and `J₀` and substitute the equalities of pairs and splittings. The factors agree by reflexivity, using proof irrelevance for continuity.
4. Apply `EvenOrthogonalArthurCorrectionProductStatement` at the flag `⟨c₀, some a⟩` with `J₀` and the central identity for `π`. Unfold `B` and rewrite the factors in the goal using step 3 to obtain exactly this product identity.
