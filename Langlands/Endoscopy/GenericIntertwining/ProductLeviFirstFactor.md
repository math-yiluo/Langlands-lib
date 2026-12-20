# Normalized operators acting on the first factor of a product outer Levi

This module states that a normalized intertwining operator inside a product outer
Levi `L ≅ H₁ × H₂`, for a Weyl representative lying in the first factor, is the
tensor product of the normalized operator of the first factor and the identity on
the second factor. This is the descent step `R^{M'}(w, π_{M'}) = R^{GL}(w, τ) ⊗ id`
on `M' ≅ GL_{k_1+⋯+k_t}(E) × G₀` for a block-preserving permutation, used in the
proof of Lemma 6.2.1 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining
relations and co-tempered A-packets of classical groups* (arXiv:2410.13504v3,
pp. 104–105, TeX lines 7632–7645), where it is part of the application of
Lemma 2.7.2 of Kaletha–Mínguez–Shin–White, *Endoscopic classification of
representations: inner forms of unitary groups* (arXiv:1409.3731, Section 2.7).
Mathematically, in the range of convergence the unnormalized Weyl integral on `L`
is, under `Ind_{P ∩ L}^L(σ₁ ⊠ σ₂) ≅ Ind_{P₁}^{H₁}σ₁ ⊗ Ind_{P₂}^{H₂}σ₂`, the Weyl
integral on `H₁` tensored with the identity; both sides are normalized by the same
factor `r` and continued to the parameter zero. The mirror statement, for a
representative in the second factor, is in
`Langlands.Endoscopy.GenericIntertwining.ProductLeviSecondFactor`.

## Setting

The ambient objects are those of `Langlands.Endoscopy.GenericIntertwining.NormalizedStep`:
an outer parabolic `D : OuterParabolic Q L U` of `G`, refinements `S T : Refinement D`
with Levi identification `e : T.M ≃ₜ* S.M`, a representative `w : L`, and a line
`z ↦ π z` of smooth representations of `S.M` on one carrier `V`, with
`Refinement.family S π hπ z` the corresponding smooth representation. `J z` is an
intertwiner from the induction `S.inside (family z)` to `T.inside (pullback e (family z))`
of the inner parabolics of `L`. The product structures are those of
`Langlands.Endoscopy.GenericIntertwining.ProductLevi`: `X z : ProductLevi S (family z) θ (σ₁ z) σ₂`
identifies `S.inside (family z)` with `Ind_{P₁}^{H₁}(σ₁ z) ⊗ Ind_{P₂}^{H₂}σ₂` pulled back
along `θ : L ≃ₜ* H₁ × H₂` (`ProductLevi.equiv`), and likewise `Y z` for the target.
The weak Weyl integral `HasWeylIntegral` is that of
`Langlands.Endoscopy.GenericIntertwining.WeylStepIntegral`.

## Declarations

- `ProductLevi.FirstLine S T w e π hπ θ σ₁ σ₁' σ₂ X Y J J₁ ρ₁ ι₁ N₁ N₁' w₁ ν₁ ν κ r s Ω`:
  the data of a line of inner operators `J z` on `L` and a line of linear maps
  `J₁ z : SmoothFunctions P₁ (σ₁ z) → SmoothFunctions P₁' (σ₁' z)` on the first factor,
  with the second factor `σ₂` fixed. Its fields:
  - `carrier`: the carriers `(X z).carrier⁻¹` and `(Y z).carrier⁻¹ : W₁ ⊗ W₂ → V` are
    all equal to `(X 0).carrier⁻¹`;
  - `continuous`, `levi`: `ι₁ : M₁ →* S.M ∩ L` is continuous and, through every
    `(X z).carrier`, `π z (ι₁ x)` acts on `W₁ ⊗ W₂` as `ρ₁ z x ⊗ id`; the
    representation `ρ₁ z` of `M₁` on `W₁` is the one whose smooth dual tests the
    Weyl integral on `H₁`;
  - `representative`: `θ w = (w₁, 1)`;
  - `radical`: `θ` maps the target radical `T.N ∩ L` into `N₁' × 1`;
  - `measure`, `quotient`: `κ` is a measure preserving measurable equivalence from
    the Weyl quotient of `(N₁, N₁', w₁)` with `ν₁` to that of
    `(S.N ∩ L, T.N ∩ L, w)` with `ν`, sending the class of `y₁` to the class of `y`
    whenever `θ y = (y₁, 1)`;
  - `inner`: for `z ≠ s` near `s`, every `φ ∈ S.inside (family z)` has Weyl integral
    `r z • (J z φ)(1)` on `L` at `1` with respect to `ν`;
  - `factor`: for `z ≠ s` near `s`, every `f ∈ Ind_{P₁}^{H₁}(σ₁ z)` has Weyl integral
    `r z • (J₁ z f)(h)` on `H₁` at every `h ∈ H₁` with respect to `ν₁`, tested by
    the smooth dual of `ρ₁ z`;
  - `regular`: for every `f₀ ∈ Ind_{P₁}^{H₁}(σ₁ 0)` and `g₂ ∈ Ind_{P₂}^{H₂}σ₂` there is
    a line `f z` with `f 0 = f₀` such that, for all `l ∈ L`, `h ∈ H₁` and linear
    functionals `ℓ` on `V` and `ℓ₁` on `W₁`, the coefficients
    `z ↦ ℓ((J z (X z (f z ⊗ g₂)))(l))` and `z ↦ ℓ₁((J₁ z (f z))(h))` are
    meromorphic on `Ω` and continuous at `0`.
- `ProductLevi.FirstNormalizedStatement`: if `S.M` is closed in `G`, `Ω` is
  preconnected and contains `s` and `0`, `r z ≠ 0` for `z ≠ s` near `s`, and the
  data form a `FirstLine`, then for every `t` in the tensor product of the factor
  inductions at zero,
  `J 0 ((X 0).equiv t) = (Y 0).equiv ((J₁ 0 ⊗ id) t)`.

## Remarks

The representative `w` lies in the factor `H₁`, so the Weyl integrand of
`X z (f ⊗ g₂)` at `l` is `(X z).carrier⁻¹(· ⊗ g₂((θ l)₂))` applied to the Weyl
integrand of `f` at `(θ l)₁`; this is why the factor operator is assumed to be
given by its Weyl integral at every point of `H₁`, while the inner operator, being
an intertwiner, is assumed to be given by its Weyl integral at `1`. The smooth dual
of `ρ₁ z` is used only to test the weak integral on `H₁`; any representation
compatible with `π z` through `ι₁` as in `levi` may be used. The statement does not
assume that the inner operator equals `J₁ ⊗ id` at any parameter: near `s` this
follows from the two Weyl integrals and the uniqueness of weak integrals for the
closed Levi `S.M`, and at zero from the meromorphy and continuity in `regular`.
