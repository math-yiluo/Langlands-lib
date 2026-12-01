# Injectivity of the Hecke operators of a simple type of kind (a): proof

The module `Langlands.BushnellKutzko.PositiveDepthTypeHeckeInjectivityProof` proves

`positiveDepthTypeHeckeInjectivity : PositiveDepthTypeHeckeInjectivityStatement.{uF, uρ, uπ}`.

The statement (module `Langlands.BushnellKutzko.PositiveDepthTypeHeckeInjectivityStatement`)
says: let `F` be a nonarchimedean local field, `n > 0`, `ψF : AddChar F ℂ`, and `ρ` a smooth
complex representation of a subgroup `J` of `GL_n(F)` such that `(J, ρ)` is exhibited as a
simple type of kind (a) by `IsSimpleTypeData ψF S q e (glRepresentationToAut ρ)` (BK93
(5.5.10)(a)). Let `x ∈ GL_n(F)` have image under `Matrix.GeneralLinearGroup.toLin` in
`B_β^× = centralizerUnitGroup S.b`, and let `Θ` be a nonzero element of
`intertwiningSpace ρ ρ x`. Then for every smooth complex representation `π` of `GL_n(F)` and
every `Φ ∈ Hom_J(ρ, π)`, `typeHeckeMean ρ π x Θ Φ = 0` implies `Φ = 0`. The universes of the
field, of the carrier of `ρ` and of the carrier of `π` are independent.

## Source

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993), `bushnell-kutzko-1993-admissible-dual-gln` (SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`; PDF page = printed page
+ 12): Main Theorem (5.6.6), printed p. 190, and its proof in (5.6.7)–(5.6.15), printed
pp. 190–193; Proposition (5.5.11), printed p. 185; the Hecke algebra formalism of §4.1,
printed pp. 143–144, and (4.2.4), printed p. 148.

In BK93 the statement is a consequence of (5.6.6): a function of `H(G, λ)` supported on one
intertwining double coset is a nonzero multiple of the image `Ψ[w]` of a standard basis
element of the affine Hecke algebra, hence invertible, so it acts bijectively on
`Hom_J(λ, π)`. The page of `PositiveDepthTypeHeckeInjectivityStatement` explains how
`typeHeckeMean` corresponds to that action. The proof here does not construct the
isomorphism `Ψ`. It proves the invertibility of the functions supported on one double coset
directly, from two properties of the intertwining that BK93 establish in the course of the
proof of (5.6.6): the dimension bound (5.6.15) together with (5.5.11), and the
multiplication of supports along reduced words (5.6.11)–(5.6.13).

## Proof

The theorem composes four theorems of the Library. The first three give invertibility:

1. `positiveDepthTypeIntertwiningDimension : PositiveDepthTypeIntertwiningDimensionStatement`
   (module `PositiveDepthTypeIntertwiningDimensionProof`): for `y` with image in `B_β^×`, the
   space `intertwiningSpace ρ ρ y` has dimension at most one.
2. `positiveDepthTypeHeckeFactorization : PositiveDepthTypeHeckeFactorizationStatement`
   (module `PositiveDepthTypeHeckeFactorizationProof`): every intertwining double coset
   `J y J` with `y` in `B_β^×` is `J p s₁ ⋯ s_k J` for an element `p` normalizing `J` and
   involutions `sᵢ`, with the support conditions on `J sᵢ J sᵢ J` and on the successive
   products stated there.
3. `positiveDepthTypeHeckeInvertibilityReduction :
   PositiveDepthTypeHeckeInvertibilityReductionStatement` (module
   `PositiveDepthTypeHeckeInvertibilityReduction`): items 1 and 2 imply
   `PositiveDepthTypeHeckeInvertibilityStatement`, the invertibility under coset convolution
   of the Hecke kernel `cosetKernel ρ x Θ` supported on `J x⁻¹ J`.

Then `positiveDepthTypeHeckeInjectivityReduction :
PositiveDepthTypeHeckeInjectivityReductionStatement` (module
`PositiveDepthTypeHeckeInjectivityReduction`) turns invertibility into injectivity: the action
of `cosetKernel ρ x Θ` on `Hom_J(ρ, π)` is a positive integer multiple of
`typeHeckeMean ρ π x Θ`, and a kernel with a convolution inverse acts injectively.

So the proof term is

```lean
positiveDepthTypeHeckeInjectivityReduction
  (positiveDepthTypeHeckeInvertibilityReduction positiveDepthTypeIntertwiningDimension
    positiveDepthTypeHeckeFactorization)
```
