# A stable maximal torus from the inner form, proof

The module `Langlands.Endoscopy.LocalDuality.InnerFormStableTorusSplit`
proves

`Langlands.Endoscopy.LocalDuality.innerFormStableTorusSplit :
InnerFormStableTorusSplitStatement`,

that is, `InnerFormTwistStatement → TwistedFormStableTorusStatement →
InnerFormStableTorusStatement`.

## Proof

Given the data `F`, `K`, `G`, `Z`, `z`, `c` of
`InnerFormStableTorusStatement`, `InnerFormTwistStatement` gives a group
scheme `H` over `F` with affine structure morphism and locally of finite type,
and an isomorphism `e : H_K ≅ G_K` whose map on `K`-points carries `σ • h` to
`c(σ) σ(·) c(σ)⁻¹`. This is the hypothesis of
`TwistedFormStableTorusStatement` for `G`, `H`, `e` and `c`; the instances for
`H` are passed explicitly. The conclusion of that statement is, clause for
clause, the conclusion of `InnerFormStableTorusStatement`.

This is the order of the argument in J.-P. Serre, *Galois cohomology*,
Springer 1997, III §4.3, proof of Lemma 6 (printed p. 145): twist the group by
the cocycle, then take a maximal torus of the twisted group defined over the
ground field.
