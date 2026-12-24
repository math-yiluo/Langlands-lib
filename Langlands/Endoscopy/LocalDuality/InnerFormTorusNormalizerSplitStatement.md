# The torus normalizer of an inner form from a stable maximal torus

`Langlands.Endoscopy.LocalDuality.InnerFormTorusNormalizerSplitStatement : Prop`
is the implication

`InnerFormStableTorusStatement → TorusPointsStructureStatement →
InnerFormTorusNormalizerStatement`

(all in `Langlands.Endoscopy.LocalDuality`, at a common universe `u`). It
separates the algebraic input of the proof of the theorem of Borel–Serre
(J.-P. Serre, *Galois cohomology*, Springer 1997, III §4.3, proof of
Theorem 4) into the existence of a maximal `F`-torus of every inner form
(`InnerFormStableTorusStatement`) and the structure of the maximal tori of
`G_K` on `K`-points (`TorusPointsStructureStatement`); what remains is group
theory.

## Mathematical origin

Given the data of `InnerFormTorusNormalizerStatement`, take the `⋆`-stable
maximal torus `T` of `InnerFormStableTorusStatement`, the subgroup `G0` of
`TorusPointsStructureStatement`, `N` the normalizer of `T` in `G(K)` and `C`
the centralizer of `T` in `G0`. The clauses on `N` and `C` follow from those on
`T` and `G0`. Springer's lemma (Serre, III §4.3, Lemma 6, proved there by
III §2.2, Lemma 1) is the remaining clause: for a cocycle `b` of the twisted
action, `c'(σ) = b(σ) c(σ)` has the same central defect as `c`; a maximal torus
`T'` stable under the twist by `c'` is conjugate to `T`, `T' = g⁻¹ T g`, and then
`g b(σ) (σ ⋆ g)⁻¹` normalizes `T` for every `σ`.

The module states the implication and does not prove it.
