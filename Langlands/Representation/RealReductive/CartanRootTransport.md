# Transport of roots by elements normalizing a Cartan subalgebra

For a linear real reductive group `R`, a Lie subalgebra `𝔥` of `𝔤` and `g ∈ G` with
`Ad(g) 𝔥 = 𝔥` (the hypothesis `hg : R.conjSubalgebra g 𝔥 = 𝔥`), the module transports
`ℝ`-linear functionals `β : 𝔥 → ℂ` by

`g · β = β ∘ Ad(g)⁻¹|_𝔥` (`cartanRootTransport hg β`)

and proves the following.

- `map_cartanRootSpace_transport`: `Ad(g)` (on `𝔤_ℂ`, `complexAdjoint g`) maps the root space
  `𝔤_β` onto `𝔤_{g·β}`.
- `cartanRootCharacter_transport`: `ξ_{g·β}(h') = ξ_β(h)` whenever `h, h'` lie in the Cartan
  subgroup `H = cartanSubgroup 𝔥` and `h' = g h g⁻¹`.
- `isCartanRoot_transport_iff`, `isImaginaryCartanRoot_transport_iff`: `g · β` is a root, an
  imaginary root, exactly when `β` is.
- `isCartanPositiveSystem_image_transport`: the image of a positive system `P` under `β ↦ g · β`
  is a positive system.
- `isConjugatePositiveSystem_iff_eq_image`: for `n ∈ ⁰G` with `Ad(n) 𝔥 = 𝔥`,
  `IsConjugatePositiveSystem 𝔥 n P P'` (module `InvariantIntegralRegularityStatement`: `α ∈ P'`
  exactly when `α ∘ Ad(n) = β` on `𝔥` for some `β ∈ P`) holds exactly when `P'` is the image of
  `P` under `β ↦ n · β`.

The supporting definitions are `cartanAdjoint hg` and `cartanAdjointInv hg`, the restrictions of
`Ad(g)` and `Ad(g)⁻¹ = Ad(g⁻¹)` to `𝔥`, which are inverse linear maps of `𝔥`. The transport is
additive, commutes with negation, and is a bijection of the functionals on `𝔥`
(`cartanRootTransport_injective`, `cartanRootTransport_surjective`);
`eq_cartanRootTransport_iff` characterizes `α = g · β` by `α(Ad(g) Y') = β(Y')` for `Y' ∈ 𝔥`.

## Proof

`Ad(g)` maps `𝔥` onto `𝔥` by `hg` (`adjoint_mem_of_conjSubalgebra_eq`), and `Ad(g⁻¹)` does too,
so both restrict to `𝔥`. For `X ∈ 𝔤_β` and `Y ∈ 𝔥`,
`[1 ⊗ Y, Ad(g) X] = Ad(g)[1 ⊗ Ad(g)⁻¹ Y, X] = β(Ad(g)⁻¹ Y) Ad(g) X`, so `Ad(g)` maps `𝔤_β` into
`𝔤_{g·β}`; symmetrically `Ad(g)⁻¹` maps `𝔤_{g·β}` into `𝔤_β`, whence equality of the image.

For the root characters, `Ad(g)` restricts to a linear isomorphism `e : 𝔤_β → 𝔤_{g·β}`, and
`Ad(h')|_{𝔤_{g·β}} = e ∘ Ad(h)|_{𝔤_β} ∘ e⁻¹` because `Ad(g h g⁻¹) Ad(g) = Ad(g) Ad(h)`; the
determinants agree by `LinearMap.det_conj`.

Since `Ad(g)` maps `𝔤_β` onto `𝔤_{g·β}`, one space is zero exactly when the other is; with the
injectivity and additivity of the transport this gives the statements on roots and imaginary roots
(the values of `g · β` are values of `β`). The three conditions defining a positive system
(`IsCartanPositiveSystem`: the roots are the disjoint union of `P` and `−P`, and `P` is closed
under sums that are roots) transfer to the image because the transport is a bijection compatible
with negation, sums and roots. The last statement is `eq_cartanRootTransport_iff` applied to each
element.
