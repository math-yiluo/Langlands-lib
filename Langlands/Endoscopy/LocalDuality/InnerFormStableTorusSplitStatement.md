# A stable maximal torus from the inner form

`Langlands.Endoscopy.LocalDuality.InnerFormStableTorusSplitStatement : Prop`
is the implication

`InnerFormTwistStatement → TwistedFormStableTorusStatement →
InnerFormStableTorusStatement`

(all in `Langlands.Endoscopy.LocalDuality`, at a common universe `u`). It
separates the proof of `InnerFormStableTorusStatement` as J.-P. Serre,
*Galois cohomology*, Springer 1997, III §4.3 (proof of Lemma 6, printed
p. 145) gives it into two steps: the construction of the inner form of `G`
defined by `c` (`InnerFormTwistStatement`, Serre I §5.3 and III §1.3), and a
maximal `F`-torus of such a twisted form, read on `K`-points of `G`
(`TwistedFormStableTorusStatement`).

## Mathematical origin

Given `F`, `K`, `G`, `z`, `c` as in `InnerFormStableTorusStatement`,
`InnerFormTwistStatement` gives a group scheme `H` over `F`, affine and
locally of finite type, and `e : H_K ≅ G_K` whose map on `K`-points carries
`σ • h` to `c(σ) σ(·) c(σ)⁻¹`. This is the hypothesis of
`TwistedFormStableTorusStatement` for `G`, `H`, `e` and `c`, whose conclusion
is that of `InnerFormStableTorusStatement`.

The module states the implication and does not prove it.
