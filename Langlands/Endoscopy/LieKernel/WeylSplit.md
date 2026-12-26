# Self-dual measures of an orthogonal direct sum

Module `Langlands.Endoscopy.LieKernel.WeylSplit`.

Let `V` be a vector space over a field `F` with a symmetric nondegenerate bilinear form `B`, and
let `p` and `q` be complementary subspaces (`IsCompl p q`) that are orthogonal for `B`
(`B v w = 0` for `v ∈ p`, `w ∈ q`). The module proves:

1. `disjoint_orthogonal`: `p` meets its `B`-orthogonal only in `0`.
2. `nondegenerate_restrict`: the restriction `B.restrict p` is nondegenerate (and, applied to
   `q, p`, so is `B.restrict q`).
3. `isSymm_restrict`: the restriction of a symmetric form to a subspace is symmetric.
4. `isSymm_prod`, `nondegenerate_prod`: the orthogonal sum `prodBilinForm B₁ B₂` of two
   symmetric (and nondegenerate) forms on `W₁ × W₂` is symmetric (and nondegenerate).
5. `map_add_prod`: when `F` is a nonarchimedean local field, `V` is finite-dimensional with its
   module topology and Borel σ-algebra, and `ψ` is a unitary additive character of `F`, the
   self-dual measure `pairingSelfDualMeasure ψ B` on `V` is the image of the product
   `pairingSelfDualMeasure ψ (B.restrict p) ⊗ pairingSelfDualMeasure ψ (B.restrict q)` under the
   addition map `p × q → V`, `(v, w) ↦ v + w`.

Statement (5) is the familiar fact that the self-dual Haar measure of an orthogonal direct sum is
the product of the self-dual Haar measures of the summands (for the Fourier transform
`f̂(y) = ∫ f(x) ψ(B(x, y)) dx`, Tate's thesis and Weil, *Basic number theory*, VII §2). In the
Weyl integration formula on a Lie algebra it splits the self-dual measure of `𝔤` along
`𝔤 = 𝔱 ⊕ 𝔱^⊥`, with `𝔱` a Cartan subalgebra.

## Proofs

(1) If `v ∈ p` is orthogonal to `p`, write any `u ∈ V` as `a + b` with `a ∈ p`, `b ∈ q`; then
`B a v = 0` by assumption on `v`, and `B b v = B v b = 0` by symmetry and orthogonality of `p`
and `q`. So `B u v = 0` for all `u`, and `v = 0` by nondegeneracy.

(2) follows from (1) by `LinearMap.BilinForm.nondegenerate_restrict_of_disjoint_orthogonal`.

(3) and (4) are direct: for (4), a vector `(v₁, v₂)` orthogonal to all of `W₁ × W₂` is in
particular orthogonal to every `(a, 0)` and `(0, b)`, so `v₁ = 0` and `v₂ = 0`; a symmetric form
separating on the left is nondegenerate.

(5) By `pairingSelfDualMeasure_prod` (in
`Langlands/HarmonicAnalysis/UnitConjugation/SelfDualPi.lean`), the product measure is the
self-dual measure of the orthogonal sum `prodBilinForm (B.restrict p) (B.restrict q)` on
`p × q`. The linear isomorphism `Submodule.prodEquivOfIsCompl p q : p × q ≃ V`, `(v, w) ↦ v + w`,
carries this form to `B`, because the cross terms `B v w'` and `B w v'` vanish by orthogonality.
`map_selfDualMeasure_pairing_of_modulus_eq_one` (in
`Langlands/HarmonicAnalysis/UnitConjugation/SelfDualPairingTransport.lean`), applied with the
identity as the change of pairing, whose determinant has modulus `1`, then says that the image of
the self-dual measure of `p × q` under this isomorphism is the self-dual measure of `B`.
