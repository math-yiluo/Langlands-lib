# Intertwining spaces of a simple type of kind (a) at elements of `B_β^×`

`Langlands.BushnellKutzko.PositiveDepthTypeIntertwiningDimensionStatement` gives the bound

```lean
Module.finrank ℂ (intertwiningSpace ρ.representation ρ.representation y) ≤ 1
```

It quantifies over nonarchimedean local fields `F`, integers `n > 0`, additive characters
`ψF : AddChar F ℂ`, subgroups `J` of `GL_n(F)`, and smooth complex representations `ρ` of `J`.
The hypothesis `IsSimpleTypeData ψF S q e (glRepresentationToAut ρ)` exhibits a simple type of
kind (a) for the stratum `S`, defining-sequence choice `q` and period `e`. The bound applies to
every `y ∈ GL_n(F)` whose image under `Matrix.GeneralLinearGroup.toLin` lies in
`B_β^× = centralizerUnitGroup S.b`. The field and the representation carrier have independent
universes.

`intertwiningSpace ρ ρ y` consists of the homomorphisms from `h ↦ ρ(y h y⁻¹)` to `ρ` on
`y⁻¹Jy ∩ J`. The pair isomorphism supplied by `IsSimpleTypeData` identifies the carrier of `ρ`
with a finite-dimensional tensor product, so the intertwining space is finite-dimensional.
The inequality allows dimension zero and gives dimension one at every element of `B_β^×` that
intertwines `ρ`.

## Relation to the source

Through the pair isomorphism, write `λ = κ ⊗ σ` for the simple type on `J = J(β, 𝔄)`. Let
`E = F[β]`, `B = End_E(V)` and `𝔅 = 𝔄 ∩ B`. The Iwahori subgroup `U(𝔅_m)` from (5.5.1) lies in
`U(𝔅)`. The block-diagonal maximal `𝔬_E`-order `𝔐(𝔅)` of (5.5.3) has unit group mapping onto
`U(𝔅)/U¹(𝔅) ≅ GL_f(k_E)^e`.

Write `x = Matrix.GeneralLinearGroup.toLin y`. Conjugating the Lean domain by `x` sends
`h` to `h' = x h x⁻¹`. In these coordinates the intertwiner goes from `λ(h')` to
`λ(x⁻¹ h' x)` on `J ∩ x J x⁻¹`, which is the Hom in BK93 (5.1.7) at `x⁻¹`.
It therefore suffices to bound the dimension of the source Hom `I_z(λ)` for every
`z ∈ B^×`.

If `I_z(λ)` is nonzero, (5.3.2)(ii) gives `dim I_z(λ) = dim I_z(σ)` with both
representations on `J`. Restricting the intertwining relation to `U(𝔅)` gives an injection
from `I_z(σ)` to `I_z(σ | U(𝔅))`. By (5.5.4), write `z = u w u'` with
`u, u' ∈ U(𝔅_m)` and monomial `w ∈ W̃`. Multiplication by the representation operators
for `u` and `u'` identifies the restricted spaces at `z` and `w`, so `w` intertwines
`σ | U(𝔅)`. Thus (5.5.5) makes `w` a normalizer of `𝔐(𝔅)^×`.

For two distinct coordinates `i, j` in the same block, conjugate the elementary matrices
`1 + E_ij` and `1 + E_ji` by `w`. Both results lie in `𝔐(𝔅)^×`, so the two image
coordinates lie in a single block. The off-diagonal entries are opposite powers of the
uniformizer, and integrality of both forces those powers to be zero. Hence `w` permutes the
blocks and has a common uniformizer exponent within each block. For a block of size one,
these properties follow directly from the monomial form. Write `w = v m`, where
`m ∈ 𝔐(𝔅)^×` performs the internal permutations and
`v ∈ W̃(𝔅) = W₀(𝔅) ⋉ D(𝔅)` uses the position-preserving block permutations of (5.5.8)
and block scalars of (5.5.9). This gives a representative `v` in the same
`U(𝔅)`-double coset as `z`.

Since `U(𝔅) ⊆ J`, `z` and `v` belong to the same `J`-double coset. Multiplication by
the corresponding `λ`-operators identifies `I_z(λ)` with `I_v(λ)`. Now (5.6.15) gives
`dim I_v(λ) ≤ 1`. Together with the zero-dimensional case and the isomorphism with
the Lean Hom at `y`, this yields the stated bound.

## Source

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993), `bushnell-kutzko-1993-admissible-dual-gln`, SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`.
The Hom conventions are in (4.1.2), printed p. 144, and (5.1.7), printed p. 160.
See (5.3.2)(ii), printed pp. 176–177, (5.5.1)–(5.5.5), printed pp. 181–183,
(5.5.8)–(5.5.10)(a), printed pp. 183–184, and (5.6.15), printed p. 193.
PDF page = printed page + 12.
