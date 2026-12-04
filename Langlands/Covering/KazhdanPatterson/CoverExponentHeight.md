# The common function space for covered determinant twists

Let `F` be a nonarchimedean local field, `σ` a central two-cocycle of `GL_r(F)` with values in
`μ_n(F)` where `n` is nonzero in `F`, and `D` a local splitting giving the cover `σ.Extension`
its topology. For a block shape `B` of `r`, `kpParabolicTriple σ D hn B` gives the covered
standard parabolic `P = M ⋉ U`. Here `P` and `M` are the full preimages of the linear standard
parabolic and Levi, and `U` is the image of the linear unipotent radical under its canonical
splitting `kpRadicalSection`.

## Definitions

`kpParabolicExponentModulus σ D hn B a` is the positive character
`p ↦ ∏ᵢ |det pᵢ| ^ aᵢ` of the covered parabolic, where `pᵢ` is the `i`-th diagonal block of the
image of `p` in the linear Levi (the Levi projection of the parabolic followed by
`coveredLeviBlockProjection`), `|·|` is the normalized absolute value, and `a : Fin B.length → ℝ`
gives the exponents.

`kpExponentHeight σ D hn B hr a` (for `0 < r`) is an Iwasawa height on the covered parabolic: the
compact subgroup is the full preimage `K` in the cover of the integral group `GL_r(𝒪)`, and the
character is `kpParabolicExponentModulus σ D hn B a`.

## Results

`realPowerCharacter_kpParabolicExponentModulus`: the `s`-th real power of
`kpParabolicExponentModulus σ D hn B a` equals `coveredLeviBlockRealPowerCharacter B σ (s • a)`
composed with the Levi projection of the covered parabolic.

## Construction of the height

`K` is open by continuity of the covering projection and compact because the covering projection
is proper (`isProperMap_projection`). Every `g` of the cover factors as `p k` with `p` in the
covered parabolic and `k ∈ K`. This follows by lifting the linear Iwasawa decomposition
`GL_r(F) = (upper triangular) · GL_r(𝒪)` through the surjective projection. Each block
determinant norm is a positive character with open kernel. It is therefore trivial on the compact
subgroup `K ∩ P`, so the exponent modulus is `1` there, as an Iwasawa height requires. Through
`IwasawaHeight.family` the height identifies the real power twists of an induced representation
with one family on a common space, and it gives continuity of the scalar matrix coefficients.
