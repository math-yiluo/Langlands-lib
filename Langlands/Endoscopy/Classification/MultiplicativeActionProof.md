# Proof of the multiplicative action by paired normalized self-intertwiners

`multiplicativeAction` proves `MultiplicativeActionStatement` (module
`MultiplicativeActionStatement`): under the four pointwise inputs, the paired
normalized self-intertwiners of the words factor through a group homomorphism from the
finite group `Presentation.Normalizer` (`NormalizerGroup`). The module then derives
bijectivity and finite order. The argument is the one in the proof of KMSW Lemma 2.5.3
and in Arthur's paragraph containing (2.4.2), printed p. 96: a multiplicative family of
extensions, combined with the composition formula (2.3.28) for the normalized operators,
gives a homomorphism.

## The operator of a group element

For `h = (a, w)` in `p.Normalizer = Multiplicative Full × p.Weyl`, `pairedOp h` is the
linear map of `I_P(π)` given by

`pairedOp (a, w) = inflate E(w, a) ∘ R_P(w, π)`,

where `E(w, a) = R.extension p w a c : wπ ≅ π` and `inflate` applies a Levi intertwining
map to the values of sections. The operator of a word is the operator of its class:
`selfMap_eq_pairedOp` states `R.selfMap p u c = pairedOp (p.word u)`, and holds by
definition, since `p.word u` is the pair of the residual class and the signed
permutation of `u`.

The lemmas `pairedOp_apply` and `pairedOp_eq` state the value of `pairedOp h` at a
section and at a point, both by definition. `space_ext` is extensionality of sections:
two sections with the same values at all points of `G` are equal.

## The unit

`extension_one`: `E(1, 0) = id`. The input `ExtensionMultiplicative` at
`w = w' = 1`, `a = a' = 0` gives `E(1, 0) v = E(1, 0) (E(1, 0) v)`, and `E(1, 0)` is
injective. With `NormalizedUnit` (`R_P(1, π) = id`) this gives `pairedOp_one`:
`pairedOp 1 = 1`.

## Multiplicativity

`pairedOp_mul_apply` computes, at a section `f` and a point `g`, for `h = (a, w)` and
`h' = (a', w')`:

1. `pairedOp (h h') f (g) = E(ww', a + a') (R_P(ww', π) f (g))`, by definition, since
   the law of `p.Normalizer` is componentwise.
2. `= E(ww', a + a') (R_P(w, w'π) (R_P(w', π) f) (g))`, by `Translates.Composes`.
3. `= E(w, a) (E(w', a') (R_P(w, w'π) (R_P(w', π) f) (g)))`, by
   `ExtensionMultiplicative`.
4. `= E(w, a) (R_P(w, π) (inflate E(w', a') (R_P(w', π) f)) (g))`, by
   `Translates.Natural` for the isomorphism `E(w', a') : w'π ≅ π`.
5. `= E(w, a) (R_P(w, π) (pairedOp h' f) (g)) = pairedOp h (pairedOp h' f) (g)`, by
   definition.

`pairedOp_mul` concludes `pairedOp (h h') = pairedOp h ∘ pairedOp h'` by
`space_ext`. The steps are a chain of explicit equalities of values: the sections are
smooth functions in a subtype, and the proof states each intermediate term instead of
rewriting inside them.

`action` is the resulting homomorphism `p.Normalizer →* Module.End ℂ (R.Space p c)`, and
`multiplicativeAction` takes `ρ = action` with `selfMap_eq_pairedOp`.

## Consequences

All of them assume the four inputs.

- `pairedOp_bijective`: each `pairedOp h` is bijective, with two-sided inverse
  `pairedOp h⁻¹`, since `ρ(h⁻¹) ρ(h) = ρ(1) = 1` and `ρ(h) ρ(h⁻¹) = 1`.
- `selfMap_bijective`: each `R.selfMap p u c` is bijective.
- `normalized_bijective`: each normalized operator `R_P(w, π) : I_P(π) → I_P(wπ)` is
  bijective. Indeed `pairedOp (1, w) = inflate E(w, 0) ∘ R_P(w, π)` is bijective, and
  `inflate E(w, 0)` is injective because `E(w, 0)` is a linear equivalence acting on
  values. So `R_P(w, π)` is injective, and it is surjective because a surjective
  composite with an injective left factor has a surjective right factor.
- `selfMap_mul`: if `p.word u = p.word u₁ * p.word u₂`, then
  `R.selfMap p u c = R.selfMap p u₁ c ∘ R.selfMap p u₂ c`. This is the multiplicativity
  of `u ↦ ⟨ũ, π̃_M⟩ R_P(w_u, π̃_M, ψ_M)` in AGIKMS §1.10 (printed p. 32) and in the proof
  of Lemma 6.2.1 (printed p. 104).
- `selfMap_pow_orderOf`: the order `n` of `p.word u` in the finite group is positive and
  `R.selfMap p u c ^ n = 1`. `exists_selfMap_pow_eq_one` states that some positive power
  of `R.selfMap p u c` is the identity. Hence the eigenvalues of each self-intertwiner are
  roots of unity, the finiteness used in AGIKMS §1.10 (printed p. 32) for the scalars
  `c_{[π]}`.

## Sources

- AGIKMS (arXiv:2410.13504v3), §1.10, printed p. 32, and §6.2, proof of Lemma 6.2.1,
  printed p. 104: both state that `𝒩_ψ ∋ u ↦ ⟨ũ, π̃_M⟩ R_P(w_u, π̃_M, ψ_M)` is
  multiplicative by Proposition 1.7.2 and [KMSW, Lemma 2.5.3], referring also to the
  paragraph of Arthur containing (2.4.2). On p. 32 this is the reason given for the
  scalars `c_{[π]}` being roots of unity.
- KMSW (arXiv:1409.3731), `chap2.tex`, Lemma 2.5.3 (label `lem:iopm`) and its proof.
- Arthur, *The endoscopic classification of representations*, (2.3.28), printed p. 95,
  and the paragraph containing (2.4.2), printed p. 96.
