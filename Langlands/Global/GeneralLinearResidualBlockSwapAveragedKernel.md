# The common compact average of the ordinary and spherical block-swap kernels

Throughout, `F` is a number field whose additive adele quotient is compact,
`T` and `T'` are cuspidal realizations of ranks `r + 1` and `t + 1`, and `v`
is a finite place. For a function `f` of a local `(t + 1) × (r + 1)` matrix,
`localBlockSwapCompactAverage v f X` is the average of `f (a X b⁻¹)` over
`a` in the integral subgroup of `GL_{t+1}` and `b` in the integral subgroup of
`GL_{r+1}` at `v`, each with its probability Haar measure.

## Definition

`averagedBlockSwapSectionFiber v φ s g Z` is this compact average of the
ordinary local fiber `X ↦ blockSwapTwistedKernel φ s g (localMatrix v X + Z)`.
Here `blockSwapTwistedKernel φ s g Z` is the twisted section `twisted φ s` at
`w · u'(Z) · g`, where `w` is the block Weyl representative and `u'(Z)` is the
upper block unipotent matrix `[[I, Z], [0, I]]` of the parabolic with block
sizes `(t + 1, r + 1)`.

## Hypotheses of `localBlockSwapCompactAverage_fiber_eq`

The theorem `localBlockSwapCompactAverage_fiber_eq` assumes:

- `IsSection T T' φ`: `φ` is a smooth, right `K`-finite normalized section of
  the cuspidal tensor of `T` and the contragredient realization
  `dualRealization T'`;
- `IsSphericalSectionOutside T T' S φ`: `φ` is spherical outside the finite
  set `S`, and its normalized Levi slices are finite sums of products of cusp
  forms of `T` and of `dualRealization T'` fixed by the integral subgroups at
  every finite place outside `S`;
- the place `v` lies outside `S`;
- presentations `D` of `T`, `D'` of `T'` and `Dd` of `dualRealization T'`,
  with `v` outside each of the three exceptional sets;
- spherical parameters `d` for `D` and `D'` at `v`: a uniformizer of the
  completion at `v`, a tuple `α = d.leftTuple` enumerating the spectrum that
  `D` presents at `v`, and a tuple `β = d.rightDualTuple` enumerating the
  spectrum that `D'` presents at `v`;
- an adelic matrix `Z` whose `v`-component has integral entries, and a point
  `g` whose `v`-component lies in the integral subgroup of `GL_{r+t+2}` at `v`.

The proof uses the right invariance of `φ` under the integral subgroup at `v`
and the spherical cusp forms in its Levi slices, both supplied by
`IsSphericalSectionOutside` at `v ∉ S`, and the spectra of the three
presentations at `v`.

## The identity

For every complex `s` and every local matrix `X`,

`averagedBlockSwapSectionFiber v φ s g Z X = localBlockSwapCompactAverage v (d.kernel s) X * blockSwapTwistedKernel φ s g Z`.

The kernel `d.kernel s` is the normalized spherical section of the Borel
principal series of `GL_{r+t+2}` at the local cell `w u'(X)`, with Satake
tuple `(α_i q_v^{-s}, β_j^{-1})`: the first block is shifted by `q_v^{-s}` and
the second is the inverse of `β`. The last factor is the original twisted
section at `w u'(Z) g`; the identity holds also when this value is zero.

## Proof

`exists_blockSwapLocalFiber_twistedKernel` uses the integrality of `Z_v` and
`g_v` and the right integral invariance of the section at `v ∉ S` to compute
the fiber by the section at the local block-swap cell. By
`twisted_blockAt_compactLevi_mul`, the compact action `X ↦ a X b⁻¹` becomes
left translation by the exchanged source Levi `(b, a)`, with a right factor in
the integral subgroup that the section absorbs.

`OpenCell.exists_eq_upper_mul_blockSum_mul` writes the local cell as an upper
block unipotent element times a block-diagonal element `(g₁, g₂)` times an
integral element. With `exists_twistedLeviSlice_at_integral` and
`twisted_blockAt_cell_eq_levi`, the averaged ordinary fiber equals
`compactLeviSectionAverage v φ s M k g₁ g₂` for a base Levi `M` and a compact
point `k`.

`compactLeviSectionAverage_eq` evaluates this average with the presentation
`D` and the tuple `α` for the first block, and the presentation `Dd` with the
tuple `β⁻¹` for the second block. The tuple `β⁻¹` enumerates the spectrum of
`Dd` at `v`, because `Dd` presents the contragredient of `T'`: by
`CuspidalOperatorRealization.eigenvalues_eq_map_inv_of_isContragredientOf`, its eigenvalues are the
inverses of those of `D'`. The compact translates have determinant norm one, so the local modulus and
height factor is constant on the average. The result is this factor,
the averaged Borel spherical coefficients for `α` at `g₁` and for `β⁻¹` at
`g₂`, and the twisted section at the base point, which equals
`blockSwapTwistedKernel φ s g Z`.

On the Borel side, `shiftedSphericalSection_eq_leviValue` identifies the shifted spherical
section at the cell with the product of the two block spherical sections for
`α` and `β⁻¹` and the same modulus and height factor, since the Weyl element and
the integral correction have determinant norm one. Integrating over the compact
Levi separates the two block integrals and gives the same two coefficients.
Comparing the two products proves the identity.

## Source

Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989),
§I.1, pp. 606–607 (two-block induction and intertwining operators) and §III.1,
pp. 649–650 (unramified representations and compact-fixed sections outside a
finite set of places).
