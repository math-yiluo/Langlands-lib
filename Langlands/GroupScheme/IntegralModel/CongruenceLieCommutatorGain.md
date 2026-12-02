# Lie-lattice depth gain from a level-one commutator bound

Let `R` be a Henselian discrete valuation ring with fraction field `K` and maximal
ideal `𝔪`, and let `G` be an affine group over `K`.

`GenericLie.mem_of_smul_mem_maximalIdeal_smul` cancels a uniformizer `ϖ` in the
generic Lie algebra: if `ϖ • Z ∈ 𝔪 • V` for an `R`-submodule `V`, then `Z ∈ V`.
Since `𝔪 = (ϖ)`, the hypothesis gives `ϖ • Z = ϖ • Y` with `Y ∈ V`, and the
generic Lie algebra is a `K`-vector space.

`map_sub_mem_lieLattice_of_congruence` assumes the following:

* `M` and `N` are smooth models of `G` over `R`;
* `φ : M → M` extends an endomorphism `f` of `G`;
* `α : N → M` extends the identity of `G`;
* `f(g) g⁻¹` lies in the first congruence subgroup `N(R)_1` for every `g` in
  `M(R)_1`;
* `𝔪 Lie(M) ⊆ Lie(N)`.

It concludes that `df(X) - X ∈ Lie(N)` for every `X ∈ Lie(M)`.

The proof uses the congruence–Lie homomorphisms
`M(R)_1 → 𝔪 Lie(M) / 𝔪² Lie(M)` of Kaletha–Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), Proposition A.5.19(3) (p. 642). In the Library these are
`IntegralModel.congruenceLieHom` at the levels `1 ≤ 2`. Surjectivity over a
Henselian base (`congruenceLieHom_surjective`) gives `g ∈ M(R)_1` with class
`ϖ X`. Let `k = f(g) g⁻¹ ∈ N(R)_1`. Functoriality
(`Hom.congruenceLieHom_naturality`) for `φ` and for `α` compares two classes.
For `φ`, the class of `f(g) g⁻¹` is that of `df(ϖ X) - ϖ X`. For `α`, it is
the image of a representative `W ∈ 𝔪 Lie(N)` of the class of `k`. Hence
`df(ϖ X) - ϖ X - W ∈ 𝔪² Lie(M) ⊆ 𝔪 Lie(N)`. So `ϖ (df(X) - X)` lies in
`𝔪 Lie(N)`, and cancelling `ϖ` gives the claim.
