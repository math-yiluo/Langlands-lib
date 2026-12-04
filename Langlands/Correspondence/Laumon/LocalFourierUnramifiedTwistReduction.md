# Reduction of the unramified-twist compatibility to the base-line tensor comparison

Module `Langlands.Correspondence.Laumon.LocalFourierUnramifiedTwistReduction`.

Henniart (1988), §4.3, printed p. 510, observes that "from the geometric origin of `F`" the
local Fourier transform `F^(0,∞')` of Laumon (1987), Définition (2.4.2.3), printed p. 163, is
compatible with twisting by unramified `ℓ`-adic characters. The Library states this property as
`LocalFourierUnramifiedTwistStatement` (module `LocalFourierUnramifiedTwist`), on the raw local
Fourier stalks, for every additive character, every phase and the arithmetic actions of every
compatible system of maps on the vanishing cycles.

The geometric input behind Henniart's remark is stated separately as
`LocalFourierBaseLineTensorStatement` (module `LocalFourierBaseChange`): for a finite field `k`,
a prime `ℓ ≠ char k`, an additive character `ψ` and an unramified character `χ`, there is a
compatible system `T` such that, in each phase `φ`, the local kernel of the derived tensor product
`localFourierInput ℓ V ⊗ L(puncturedEndToBase k .zero)^*(unramifiedLineComplex ℓ χ)` is identified
with the local kernel of `localFourierInput ℓ V` tensored with the line, and the induced map of
stalk complexes at the closed pair is an isomorphism that multiplies the arithmetic actions of `T`
by `χ` (`IsChartUnramifiedTwist`).

## Statement

`LocalFourierUnramifiedTwistReductionStatement` is the implication, in every universe `u`,

`LocalFourierBaseLineTensorStatement.{u} → LocalFourierUnramifiedTwistStatement.{u}`.

It records that the unramified-twist compatibility of the local Fourier stalks follows from the
base-line tensor comparison. Two steps separate the two statements, both independent of the
geometry:

- the input of `LocalFourierUnramifiedTwistStatement` is the lisse tensor product
  `fieldLisseTensor ℓ V L` of `V` with the pulled-back unramified line, placed in degree zero,
  whereas `LocalFourierBaseLineTensorStatement` uses the derived tensor product of the input of
  `V` with the derived pullback of the line; these agree because the line is locally free;
- `LocalFourierUnramifiedTwistStatement` concerns the actions of an arbitrary compatible system
  `S`, whereas `LocalFourierBaseLineTensorStatement` provides the twist for one system `T`; the
  arithmetic actions on the local Fourier stalks are the same for every compatible system, as the
  special term of the vanishing-cycles triangle vanishes at the closed pair.

This file states the implication and does not prove it.

## Sources

- G. Henniart, *La conjecture de Langlands locale numérique pour GL(n)*, Ann. Sci. ENS (4) 21
  (1988), §4.3, printed p. 510 (the compatibility with unramified twists, from the geometric
  origin of the transform).
- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), Définition (2.4.2.3), printed p. 163 (the local transforms).
