# Induction inside a product outer Levi

This module reads the induction inside an outer Levi `L` as a tensor product of two
inductions when `L` is a product of two groups. It is the identification behind
statements such as

`Ind_{P'}^G(Ind_{P ∩ M'}^{M'}(τ ⊠ π₀)) = Ind_{P'}^G(τ ⊠ π₀)` with
`M' ≅ GL_n(E) × G₀`, where an operator on `M'` of the form `id ⊗ R₀` or `R_GL ⊗ id`
descends from `G` to one factor. This is the situation of the proof of Lemma 6.2.1 of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered
A-packets of classical groups* (arXiv:2410.13504v3, pp. 104–105, TeX lines 7632–7645
and 7672–7683), which applies Lemma 2.7.2 of Kaletha–Mínguez–Shin–White,
*Endoscopic classification of representations: inner forms of unitary groups*
(arXiv:1409.3731, Section 2.7): for a block-preserving permutation the operator
descends to the GL factor of `M' ≅ GL_{k_1+⋯+k_t}(E) × G₀`, and for an inner
reflection to the factor `G₀'` of `M' ≅ GL_{k_t}(E) × G₀'`, with the identity on the
other factor.

## Setting

The ambient objects are those of `Langlands.Endoscopy.GenericIntertwining.InducedStep`:
an outer parabolic `D : OuterParabolic Q L U` of `G` and a refinement
`S : Refinement D`, with inner parabolic `S.P ∩ L = (S.M) ⋉ (S.N ∩ L)` of `L`, and a
smooth representation `A` of `S.M`. `S.inside A` is the normalized induction of `A`
from `S.P ∩ L` to `L`, `S.direct A` the normalized induction from `S.P` to `G`, and
`S.slice A x f ∈ S.inside A` the section `l ↦ δ_U(l)^{-1/2} f(l x)` of a direct
function at `x ∈ G`.

## Declarations

- `Induction.leftQuotient_top_compactSpace`: the quotient of a topological group by
  itself is compact (it is a point).
- `Induction.smoothInducedTopLinearEquiv σ hσ`: for a smooth representation `σ` of the
  subgroup `⊤`, evaluation at `1` is a linear isomorphism
  `SmoothFunctions ⊤ σ ≃ V`, built from `Induction.smoothInducedTopEquiv`. It
  replaces an induction from the whole group by its inducing module.
- `Refinement.insideAction S A`: the inducing action of `S.P ∩ L` on `A`,
  `q ↦ δ^{1/2}_{S.N ∩ L}(q) · A(m(q))`, so that
  `(S.inside A).representation = smoothInduced (S.P ∩ L) (S.insideAction A)`
  (`Refinement.inside_representation`, by definition) and
  `Refinement.insideAction_apply` writes the action out.
- `ProductLevi S A θ σ₁ σ₂`: a product structure on `L`. The data are
  `θ : L ≃ₜ* H₁ × H₂`, subgroups `P₁ ≤ H₁`, `P₂ ≤ H₂` and representations
  `σ₁ : P₁ → End W₁`, `σ₂ : P₂ → End W₂` (parameters), and as fields:
  - `parabolic`: `x ∈ S.P ∩ L ↔ θ x ∈ P₁ × P₂`;
  - `carrier : A ≃ₗ[ℂ] W₁ ⊗ W₂`;
  - `equivariant`: for `q ∈ S.P ∩ L` with `θ q = (p₁, p₂)`,
    `(σ₁(p₁) ⊗ σ₂(p₂)) (carrier a) = carrier (insideAction q a)`.

  The half-characters are part of `σ₁`, `σ₂` and of `insideAction`; `equivariant`
  is the hypothesis that they match under `θ` (with the Levi projections). No
  formula for the modulus of `P₁ × P₂` is assumed.
- `ProductLevi.transport`: the equivalence of `L`-representations
  `smoothInduced (P₁ × P₂) (σ₁ ⊠ σ₂) ∘ θ ≃ S.inside A`, `f ↦ (l ↦ carrier⁻¹ (f (θ l)))`
  (`transport_eval`), an instance of `Induction.transportSmoothInducedEquiv`.
- `ProductLevi.equiv`: the equivalence of `L`-representations
  `(Ind_{P₁}^{H₁} σ₁ ⊗ Ind_{P₂}^{H₂} σ₂) ∘ θ ≃ S.inside A`, the composite of
  `Induction.BinaryTensor.equiv` (smooth induction from a product is the tensor
  product of the smooth inductions; it needs `P₁ \ H₁` and `P₂ \ H₂` compact) with
  `transport`. On pure tensors
  `equiv (f₁ ⊗ f₂) (l) = carrier⁻¹ (f₁((θ l)₁) ⊗ f₂((θ l)₂))` (`equiv_tmul_eval`).
- `ProductLevi.view`: the linear map
  `S.direct A → (G → Ind_{P₁}^{H₁} σ₁ ⊗ Ind_{P₂}^{H₂} σ₂)`,
  `view f x = equiv⁻¹ (S.slice A x f)` (`view_apply`, `equiv_view`).
- `ProductLevi.view_injective`: `view` is injective, since
  `(S.slice A x f)(1) = f(x)`.
- `ProductLevi.view_induce`: let `Y : ProductLevi T B θ σ₁' σ₂'` be a product structure
  for a second refinement `T` of the same `D`, and let `J : S.inside A → T.inside B` be
  an intertwiner with `J ∘ X.equiv = Y.equiv ∘ (J₁ ⊗ J₂)` for linear maps
  `J₁ : Ind σ₁ → Ind σ₁'`, `J₂ : Ind σ₂ → Ind σ₂'`. Then the induced operator
  `Refinement.induce J` on `G` satisfies
  `Y.view (induce J f) x = (J₁ ⊗ J₂) (X.view f x)`.

## Use for the two descents

For a block-preserving permutation, `H₁` is the general linear group of the merged GL
block and `H₂` the group of the residual factor with `P₂ = ⊤`; for an inner
reflection, `H₁` is the general linear group of the outermost block with `P₁ = ⊤` and
`H₂` the smaller classical group. `smoothInducedTopLinearEquiv` then replaces the
trivial induction by the representation itself, and
`leftQuotient_top_compactSpace` supplies the compactness that `equiv` needs on that
side. The descent of the operator is the hypothesis `hJ` of `view_induce` with `J₂`
(respectively `J₁`) the identity; this module does not prove that hypothesis for
normalized intertwining operators.
