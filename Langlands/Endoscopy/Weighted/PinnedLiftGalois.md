# Galois transport of pinned simple lifts

This file states `PinnedLiftGaloisStatement` and does not prove it. The theorem
`Langlands.Endoscopy.Weighted.Facet.pinnedLiftGalois` in the module
`Langlands.Endoscopy.Weighted.FacetInitialTransportProof` proves it.

## Statement

Let `F` be a field with separable closure `K`, let `M` be an affine group
scheme of locally finite type over `F`, and let
`P : GaloisPinningData F K M` be a Galois pinning. Let
`m : KostantRootMaps P.toSplitPinning (fun _ => 1)` be root maps with unit
coefficients, and suppose the order of the Weyl group is invertible in `K`.
Let $\sigma\in\operatorname{Gal}(K/F)$ preserve the pinning
(`KostantGalois.PreservesPinning`). For a simple root $a$ let $\sigma(a)$ be
the simple root `(P.galoisAction σ).indexEquiv a`. The statement asserts
$$
  \sigma\bigl(n_a\bigr)=n_{\sigma(a)},\qquad n_a=x_a(1)\,x_{-a}(-1)\,x_a(1),
$$
where $\sigma(\cdot)$ is coefficient transport `KostantGalois.point σ` of
`K`-points of the base change of `M`, and $n_a$ is
`KostantRootMaps.simpleLift`.

The local instance `pinnedLiftBaseChangeAffine` supplies the affineness of the
base change of `M`, which the statement needs.

## Mathematical origin

A pinning-preserving $\sigma$ carries the root subgroups $U_{\pm a}$ to
$U_{\pm\sigma(a)}$ and the pinned root vector $e_a$ to $e_{\sigma(a)}$. Hence it
carries the root maps $x_{\pm a}$, which are determined by their torus weight
and derivative, to $x_{\pm\sigma(a)}$. The pinned lifts are products of values
of these maps at $\pm1$, which are fixed by $\sigma$. The statement is this
elementary consequence of the uniqueness of root maps; it is not taken from a
source. The proof in `Langlands.Endoscopy.Weighted.KostantLiftGalois`
(`KostantGalois.point_simpleLift`) follows this outline.
