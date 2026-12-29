# Tempered products for quasi-split `SO_{2m+2}` and flags without wing

`evenOrthogonalTemperedProduct` proves `EvenOrthogonalTemperedProductStatement`.
This is the case of AGIKMS (arXiv:2410.13504v3), Proposition 1.7.2, in which
the unramified twist `π_{s₀}` has a tempered Levi parameter and the flags have
no wing. The statement assumes multiplicativity of Arthur's normalized
operators on parabolics with the given Levi. It identifies the normalized
operator of `t` with the composite of those of `r` and `s`, in that order,
followed by the map induced by the Tits correction `q.p.cast`.

## Proof

The given datum `J` supplies the factors of the normalized operators.
The correction formula also requires a central character identity, which
the proof obtains for a second datum `J₀` with the same factors.

1. Apply the first conjunct of `evenLeviScalar` to `π_{s₀}` with the
   realization `h`, the path `P`, the block pairs `J.pair`, their continuity
   proofs, the square root `ζ` of the discriminant and the splitting of `J`.
   This yields `J₀` with the prescribed pairs and splitting. The central
   identity applies to every split central cocharacter `y` because the
   premise `False → y.val (Fin.last m) = 0` holds by `False.elim`.
2. Transfer the identity at `y(-1)` from `π_{s₀}` to `π` using
   `unramifiedTwist_eval_neg_one`. The element squares to the identity, so
   its integer block valuations vanish and the twist acts trivially there.
3. Compare `PadicClassical.Parameter.factors` for `J` and `J₀`. After
   destructuring both data and substituting the equalities of pairs and
   splittings, the factors agree by reflexivity. In particular, replacing
   the torus data does not change the three scalars.
4. Unfold `B` and rewrite the goal with this equality. Apply
   `evenOrthogonalArthurCorrectionProduct` to `J₀`, the central identity
   for `π` and the given multiplicativity hypothesis.
