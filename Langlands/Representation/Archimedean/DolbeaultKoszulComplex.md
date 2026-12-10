# The Koszul complex `U(𝔤) ⊗ Λ^• 𝔞 ⊗ E` and its contraction

Lean module: `Langlands.Representation.Archimedean.DolbeaultKoszulComplex` (namespace
`Langlands.Archimedean.DolbeaultKoszul`). It is the complex on which the module
`DolbeaultCentreHomotopy` builds the homotopy for the centre of `U(𝔤)`.

## Setting

`𝔤` is a complex Lie algebra, `𝔞 ⊆ 𝔤` a subspace (`A : Submodule ℂ L`) and `E` a complex vector
space. The contraction uses a Lie subalgebra `𝔮` and right derivative data
`R = (D, S) : RightDerivativeData Q A`, both from the module `EnvelopingRightDerivative`. The main
identities assume `𝔮 + 𝔞 = 𝔤` (`hQA`) and that `𝔞` is abelian (`hA`). For a space `M`,
`lmul M x` is left multiplication by `x ∈ U(𝔤)` on the first factor of `U(𝔤) ⊗ M`. For a linear map
`θ : W → U(𝔤) ⊗ M`, `ext θ : U(𝔤) ⊗ W → U(𝔤) ⊗ M` is its `U(𝔤)`-linear extension
`x ⊗ w ↦ x · θ(w)`; `ext_lmul` states its `U(𝔤)`-linearity.

## Definitions

- `KC A E q = U(𝔤) ⊗ (Λ^q 𝔞 ⊗ E)`.
- `bdry A E q : KC_{q+1} → KC_q`, the Koszul differential, is the `U(𝔤)`-linear map with
  `∂(x ⊗ y₀ ∧ ⋯ ∧ y_q ⊗ e) = Σ_i (−1)^i x ι(yᵢ) ⊗ y₀ ∧ ⋯ ŷᵢ ⋯ ∧ y_q ⊗ e`
  (`bdry_tmul_ιMulti`, `bdry_lmul`).
- `contr E R q : KC_q → KC_{q+1}`, the contraction, is
  `κ(x ⊗ w) = wedgeMul(D(S_q x), w)`, where `wedgeMul(u ⊗ y, ω ⊗ e) = u ⊗ (y ∧ ω) ⊗ e`
  (`contr_tmul`, `wedgeMul_tmul_ιMulti`). It is not `U(𝔤)`-linear.
- For `X ∈ 𝔤` with `[X, 𝔞] ⊆ 𝔞` and `f ∈ End(E)`, the following are defined:
  - `adA X hXA`: `ad X` restricted to `𝔞`;
  - `derLam E X hXA f q = D_Λ(ad X) ⊗ 1 + 1 ⊗ f` on `Λ^q 𝔞 ⊗ E`, with `D_Λ` the derivation of
    `Λ^q 𝔞` induced by `ad X|_𝔞` (`exteriorPowerDerivation`);
  - `diagDer E X hXA f q = envAd X ⊗ 1 + 1 ⊗ derLam` on `KC_q`, the diagonal action of `X`, with
    `envAd X = [ι(X), ·]`.
- For a Lie algebra endomorphism `φ` of `𝔤` with `φ(𝔞) ⊆ 𝔞` and `g ∈ End(E)`, the following
  are defined:
  - `mapLam E φ hφA g q = Λ^q(φ|_𝔞) ⊗ g`;
  - `diagMap E φ hφA g q = envMap φ ⊗ mapLam` on `KC_q`.

## Results

- `bdry_bdry` (`𝔞` abelian): `∂ ∂ = 0`. On generators, `∂` is the wedge operator
  (`wedgeOperator`, module `CochainWedgeContraction`) of right multiplication by `ι(y)`, `y ∈ 𝔞`
  (`bdry_gen`). These operators commute because `𝔞` is abelian (`rmulA_mul_comm`), so
  `wedgeOperator_wedgeOperator_of_commute` (module `DolbeaultCasimirHomotopy`) applies.
- `bdry_contr_add_contr_bdry` (`𝔮 + 𝔞 = 𝔤`, `𝔞` abelian): `∂κ + κ∂ = 1` on `KC_{q+1}`.
  By `bdry_wedgeMul_succ`, `∂(t ∧ ω) = mulMap(t) ω − Σ_j (−1)^j (t ι(y_j)) ∧ ω̂_j` for
  `t ∈ U(𝔤) ⊗ 𝔞`. Expanding `κ∂(x ⊗ y₀ ∧ ⋯ ∧ y_q ⊗ e)` with `S_q(x ι(y)) = S_{q+1}(x) ι(y)` and
  `D(x ι(y)) = D(x) ι(y) + x ⊗ y`, the terms `(D(S_{q+1} x) ι(y_j)) ∧ ω̂_j` cancel. What remains is
  `(mulMap(D(S_{q+1} x)) + (q + 1) S_{q+1}(x)) ⊗ ω ⊗ e`, which is `x ⊗ ω ⊗ e` by the Euler identity
  `RightDerivativeData.euler`.
- `bdry_contr_zero`: `∂κ(x ⊗ w) = x ⊗ w` in degree `0`, for `x` in the left ideal `U(𝔤) 𝔞`. This
  follows from `bdry_wedgeMul_zero` and `RightDerivativeData.euler_zero`.
- `contr_lmul`: `κ` commutes with left multiplication by `ι(a)`, `a ∈ 𝔮`, since `D` and `S_q` do.
- `diagDer_lmul`: the diagonal action is a derivation for left multiplication. `bdry_diagDer`:
  `∂` commutes with `diagDer`. `contr_diagDer`: if moreover `[X, 𝔮] ⊆ 𝔮`, then `κ` commutes with
  `diagDer`, by `S_envAd` and `D_envAd`.
- `diagMap_lmul`, `bdry_diagMap`, and `contr_diagMap` (for `φ(𝔮) ⊆ 𝔮`): the same for `diagMap`,
  by `S_envMap` and `D_envMap`.
- Extensionality: `kc_ext` and `lam_ext` reduce equalities of linear maps out of `KC_q` and
  `Λ^q 𝔞 ⊗ E` to elements `x ⊗ y₁ ∧ ⋯ ∧ y_q ⊗ e`.

## Relation to the literature

For `𝔤 = 𝔮 ⊕ 𝔞`, the Poincaré–Birkhoff–Witt theorem identifies `KC_•` with
`U(𝔮) ⊗ S(𝔞) ⊗ Λ^• 𝔞 ⊗ E`, and `∂` with the Koszul differential of `S(𝔞) ⊗ Λ^• 𝔞`; `κ` is its
standard contraction, rescaled by total degree. For the abelian Lie algebra `𝔞`, the
Chevalley–Eilenberg (Koszul) complex `U(𝔞) ⊗_ℂ Λ^• 𝔞` is a free resolution of the trivial module
`ℂ`. Since `U(𝔤)` is free as a right `U(𝔞)`-module (Poincaré–Birkhoff–Witt), extension of scalars
along `U(𝔞) → U(𝔤)` takes it to a resolution
`U(𝔤) ⊗_{U(𝔞)} (U(𝔞) ⊗_ℂ Λ^• 𝔞) ≅ U(𝔤) ⊗_ℂ Λ^• 𝔞` of `U(𝔤) ⊗_{U(𝔞)} ℂ`, whose boundary is the
right-multiplication boundary `∂` above. Tensoring over `ℂ` with `E` gives `KC_•`. Compare the
Koszul resolution of a pair in A. Knapp and D. Vogan, *Cohomological Induction and Unitary
Representations*, Princeton 1995, Theorem 2.122 (printed p. 162). That source does not give the
explicit contraction; the construction here is a direct one.
