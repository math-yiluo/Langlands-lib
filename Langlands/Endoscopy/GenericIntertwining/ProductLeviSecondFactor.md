# Normalized operators acting on the second factor of a product outer Levi

This module states that a normalized intertwining operator inside a product outer
Levi `L ≅ H₁ × H₂`, for a Weyl representative lying in the second factor, is the
tensor product of the identity on the first factor and the normalized operator of
the second factor. This is the descent step
`R^{M'}(w, π_{M'}) = id_{π_{ψ_t}} ⊗ R^{G₀'}(w, π_{M_0'})` on
`M' ≅ GL_{k_t}(E) × G₀'` for an inner reflection, used in the proof of Lemma 6.2.1 of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered
A-packets of classical groups* (arXiv:2410.13504v3, pp. 104–105, TeX lines 7672–7683),
where it is part of the application of Lemma 2.7.2 of Kaletha–Mínguez–Shin–White,
*Endoscopic classification of representations: inner forms of unitary groups*
(arXiv:1409.3731, Section 2.7). Mathematically, in the range of convergence the
unnormalized Weyl integral on `L` is, under
`Ind_{P ∩ L}^L(σ₁ ⊠ σ₂) ≅ Ind_{P₁}^{H₁}σ₁ ⊗ Ind_{P₂}^{H₂}σ₂`, the identity tensored
with the Weyl integral on `H₂`; both sides are normalized by the same factor `r` and
continued to the parameter zero. The mirror statement, for a representative in the
first factor, is in `Langlands.Endoscopy.GenericIntertwining.ProductLeviFirstFactor`.

## Setting

The ambient objects are those of `Langlands.Endoscopy.GenericIntertwining.NormalizedStep`:
an outer parabolic `D : OuterParabolic Q L U` of `G`, refinements `S T : Refinement D`
with Levi identification `e : T.M ≃ₜ* S.M`, a representative `w : L`, and a line
`z ↦ π z` of smooth representations of `S.M` on one carrier `V`, with
`Refinement.family S π hπ z` the corresponding smooth representation. `J z` is an
intertwiner from the induction `S.inside (family z)` to `T.inside (pullback e (family z))`
of the inner parabolics of `L`. The product structures are those of
`Langlands.Endoscopy.GenericIntertwining.ProductLevi`: `X z : ProductLevi S (family z) θ σ₁ (σ₂ z)`
identifies `S.inside (family z)` with `Ind_{P₁}^{H₁}σ₁ ⊗ Ind_{P₂}^{H₂}(σ₂ z)` pulled back
along `θ : L ≃ₜ* H₁ × H₂` (`ProductLevi.equiv`), and likewise `Y z` for the target.
The weak Weyl integral `HasWeylIntegral` is that of
`Langlands.Endoscopy.GenericIntertwining.WeylStepIntegral`.

## Declarations

- `ProductLevi.SecondLine S T w e π hπ θ σ₁ σ₂ σ₂' X Y J J₂ ρ₂ ι₂ N₂ N₂' w₂ ν₂ ν κ r s Ω`:
  the data of a line of inner operators `J z` on `L` and a line of linear maps
  `J₂ z : SmoothFunctions P₂ (σ₂ z) → SmoothFunctions P₂' (σ₂' z)` on the second factor,
  with the first factor `σ₁` fixed. Its fields:
  - `carrier`: the carriers `(X z).carrier⁻¹` and `(Y z).carrier⁻¹ : W₁ ⊗ W₂ → V` are
    all equal to `(X 0).carrier⁻¹`;
  - `continuous`, `levi`: `ι₂ : M₂ →* S.M ∩ L` is continuous and, through every
    `(X z).carrier`, `π z (ι₂ x)` acts on `W₁ ⊗ W₂` as `id ⊗ ρ₂ z x`; the
    representation `ρ₂ z` of `M₂` on `W₂` is the one whose smooth dual tests the
    Weyl integral on `H₂`;
  - `representative`: `θ w = (1, w₂)`;
  - `radical`: `θ` maps the target radical `T.N ∩ L` into `1 × N₂'`;
  - `measure`, `quotient`: `κ` is a measure preserving measurable equivalence from
    the Weyl quotient of `(N₂, N₂', w₂)` with `ν₂` to that of
    `(S.N ∩ L, T.N ∩ L, w)` with `ν`, sending the class of `y₂` to the class of `y`
    whenever `θ y = (1, y₂)`;
  - `inner`: for `z ≠ s` near `s`, every `φ ∈ S.inside (family z)` has Weyl integral
    `r z • (J z φ)(1)` on `L` at `1` with respect to `ν`;
  - `factor`: for `z ≠ s` near `s`, every `g ∈ Ind_{P₂}^{H₂}(σ₂ z)` has Weyl integral
    `r z • (J₂ z g)(h)` on `H₂` at every `h ∈ H₂` with respect to `ν₂`, tested by
    the smooth dual of `ρ₂ z`;
  - `regular`: for every `f₁ ∈ Ind_{P₁}^{H₁}σ₁` and `g₀ ∈ Ind_{P₂}^{H₂}(σ₂ 0)` there is
    a line `g z` with `g 0 = g₀` such that, for all `l ∈ L`, `h ∈ H₂` and linear
    functionals `ℓ` on `V` and `ℓ₂` on `W₂`, the coefficients
    `z ↦ ℓ((J z (X z (f₁ ⊗ g z)))(l))` and `z ↦ ℓ₂((J₂ z (g z))(h))` are
    meromorphic on `Ω` and continuous at `0`.
- `ProductLevi.SecondNormalizedStatement`: if `S.M` is closed in `G`, `Ω` is
  preconnected and contains `s` and `0`, `r z ≠ 0` for `z ≠ s` near `s`, and the
  data form a `SecondLine`, then for every `t` in the tensor product of the factor
  inductions at zero,
  `J 0 ((X 0).equiv t) = (Y 0).equiv ((id ⊗ J₂ 0) t)`.

## Remarks

The representative `w` lies in the factor `H₂`, so the Weyl
integrand of `X z (f₁ ⊗ g)` at `l` is `(X z).carrier⁻¹(f₁((θ l)₁) ⊗ ·)` applied to the
Weyl integrand of `g` at `(θ l)₂`; this is why the factor operator is assumed to be
given by its Weyl integral at every point of `H₂`, while the inner operator, being
an intertwiner, is assumed to be given by its Weyl integral at `1`. The smooth dual
of `ρ₂ z` is used only to test the weak integral on `H₂`; any representation
compatible with `π z` through `ι₂` as in `levi` may be used. The statement does not
assume that the inner operator equals `id ⊗ J₂` at any parameter: near `s` this
follows from the two Weyl integrals and the uniqueness of weak integrals for the
closed Levi `S.M`, and at zero from the meromorphy and continuity in `regular`.
