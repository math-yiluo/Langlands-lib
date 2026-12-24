# Integral points of a hyperspecial model as a Lie lattice stabilizer

This module works in the namespace `Langlands.Endoscopy.Weighted.RationalLie`. Its main theorem is `mem_integralPoints_iff`. Let `F` be a nonarchimedean local field, `G` a connected reductive group over `F`, and `M` a smooth integral model of `G` over `𝒪[F]` whose special fibre is connected reductive (a hyperspecial model). Then a rational point `g` of `G` lies in `M.integralPoints` exactly when two conditions hold:

- `valuationHeight G g = 0`, that is, every rational character of `G` takes a unit value at `g`;
- the rational adjoint action of `g` preserves the Lie lattice of the model: `g • x ∈ lattice M ↔ x ∈ lattice M` for every `x : Space G`.

Here `RationalLie.lattice M` is the image of `Lie(M)` in `Lie(G)` under `GenericLie.equiv`, and `g • x` is the adjoint action of `RationalLie`.

The forward implication is already in the Library. The reverse implication is derived from the Cartan decomposition `G(F) = K · S(F) · K` for a hyperspecial subgroup `K = M(𝒪[F])` (the covering part of Getz–Hahn, Theorem B.5.4, in the Library as `BruhatTits.Cartan.hyperspecialModelTorusCartan`). The decomposition reduces the claim to a point of a maximal split torus, and on the torus the root values and the character values determine integrality.

## Eigenvalue bounds for lattice-preserving maps

Let `O → F` be an algebra over a field `F`, `V` an `F`-vector space that is also an `O`-module compatibly, and `v` a valuation on `F` with `v(r) ≤ 1` for `r ∈ O`.

- `exists_valuation_le_of_fg`: on a finitely generated `O`-submodule `Λ ⊆ V`, an `F`-linear functional `φ` has bounded valuation. If `Λ` is spanned by a finite set `s`, the maximum of `v(φ(e))` over `e ∈ s` is a bound. This follows by induction over the span, using the ultrametric inequality and `v(r) ≤ 1` on `O`.
- `exists_eigenvalue_bound`: let `Λ` be a lattice (`Submodule.IsLattice F Λ`: finitely generated over `O` and spanning `V` over `F`) and `X ≠ 0`. Then there is a bound `B` such that every `F`-linear `A : V → V` with `A Λ ⊆ Λ` and `A X = c X` satisfies `v(c) ≤ B`. Choose a functional `φ` with `φ(X) ≠ 0`. Every `x ∈ V` is an `F`-combination of elements of `Λ`. By induction over this combination there is a bound on `v(φ(A x))` that does not depend on `A`. For `x = X` this gives `v(c) · v(φ(X)) ≤ C`, hence `v(c) ≤ C · v(φ(X))⁻¹`.
- `eq_one_of_pow_le_of_inv_pow_le`: in a multiplicatively archimedean linearly ordered group with zero, a nonzero `a` with `a^n ≤ B` and `(a⁻¹)^n ≤ B` for all `n` equals `1`. If `1 < a`, some power of `a` exceeds `B`; if `a < 1`, apply this to `a⁻¹`.

## Torus points on weight vectors

Over an arbitrary field `k`, for a group `G` over `k`:

- `smul_scalar_comm`, `pow_smul_eq_of_smul_eq` and `inv_smul_eq_of_smul_eq`: the adjoint action is `k`-linear. Hence `g • X = c • X` implies `g^n • X = c^n • X` and, for `c ≠ 0`, `g⁻¹ • X = c⁻¹ • X`.
- `characterValue_sectionsCoeffEquiv`: for a torus `T`, a character `α` and `s ∈ T(k)`, the value of `α` at the affine point of `s` (`Lie.characterValue`) is the rational character evaluation `rationalCharacterEval`. Both are read off from the same point, compared through `rationalCharacterEval_eq_affineUnitsEquiv` and the equality of `PointTopology.rationalPointEquiv` with `AffineWeil.sectionsCoeffEquiv`.
- `smul_eq_of_mem_weightSpace`: for `i : T → G` and `X ∈ weightSpace i α`, the image `i(s)` of a rational torus point acts on `X` by the scalar `α(s)`. This is the defining property of the weight space evaluated at `s`.

## Root values and character values on a maximal split torus

From now on `F` is a nonarchimedean local field and `v` is the normalized valuation `FML.normalizedMultiplicativeValuation F`; `normalizedValuation_integer_le_one` says `v ≤ 1` on `𝒪[F]`. `pow_smul_mem_lattice_iff` and `inv_smul_mem_lattice_iff` say that if `g` preserves `lattice M` (in the sense of the `↔` above), so do `g^n` and `g⁻¹`.

`valuation_rationalCharacterEval_eq_one`: let `M` be smooth, `i : T → G` a torus, and `s ∈ T(F)` such that `i(s)` preserves `lattice M`. Then `v(α(s)) = 1` for every relative root `α ∈ relativeRoots i`. A relative root has a nonzero weight space; take a nonzero `X` in it, with eigenvalue `u = α(s)` for `i(s)`. Transport the adjoint action of `i(s)^n` and `i(s)^{-n}` to `Lie(M) ⊗ F` through `GenericLie.equiv`. There `Lie(M)` is a lattice (`IntegralModel.lieLattice_isLattice`, which uses smoothness). These maps preserve it and have eigenvalues `u^n` and `u^{-n}` on the image of `X`. By `exists_eigenvalue_bound` all `v(u)^n` and `v(u)^{-n}` are bounded, so `v(u) = 1` by `eq_one_of_pow_le_of_inv_pow_le`.

`mem_characterValuationKernel_of_relativeRoots`: let `G` be connected reductive, `i : T → G` a maximal split torus and `s ∈ T(F)`. Suppose every relative root takes a value of valuation one at `s`, and `i(s)` lies in the character valuation kernel of `G`. Then `s` lies in the character valuation kernel of `T`. Let `w : X*(T) → ℤ` be the integer valuation of the character values of `s` (`Geometry.Building.IntegerValuation.rationalCharacterValuation`). Its `ℚ`-linear extension vanishes on the relative roots by hypothesis. It also vanishes on the restrictions of the characters of `G`, by `rationalCharacterValuation_characterRestrict` and the hypothesis on `i(s)`. These span `X*(T) ⊗ ℚ` (`relativeRootsRestrictedCharactersSpan`), so the extension is zero; hence `w = 0`, and `s` lies in the kernel.

`valuationHeight_eq_zero_iff`: `valuationHeight G g = 0` holds exactly when `g` lies in `Geometry.Building.characterValuationKernel v G`. The height is minus the real cast of the integer character valuation, which agrees with `Plancherel.rationalCharacterValuation` for the normalized valuation (`rationalCharacterValuation_normalized`); the kernel is the kernel of that valuation (`rationalCharacterValuation_ker`).

## The main theorem

`mem_integralPoints_iff`, forward implication: integral points lie in the character valuation kernel (`IntegralModel.integralPoints_le_characterValuationKernel`), hence have height zero, and they preserve the Lie lattice (`RationalLie.smul_mem_lattice`).

Reverse implication: let `g` have height zero and preserve `lattice M`.

1. `IntegralModel.exists_maximalSplitTorus_of_reductive_localField` gives a closed split torus `S` of the model whose generic fibre is a maximal split torus of `G`. The Cartan decomposition `hyperspecialModelTorusCartan` writes `g = k₁ t k₂` with `k₁, k₂ ∈ M.integralPoints` and `t` the image of some `s ∈ S(F)`.
2. `t = k₁⁻¹ g k₂⁻¹` lies in the character valuation kernel of `G`: so do `g` (by `valuationHeight_eq_zero_iff`) and the integral points `k₁, k₂`. It also preserves `lattice M`, because `g`, `k₁⁻¹` and `k₂⁻¹` do.
3. By `valuation_rationalCharacterEval_eq_one` every relative root has a value of valuation one at `s`. By `mem_characterValuationKernel_of_relativeRoots`, `s` lies in the character valuation kernel of the split torus.
4. `IntegralModel.map_genericHom_mem_integralPoints_of_split_characterKernel` then puts `t` in `M.integralPoints`, and so `g = k₁ t k₂` is integral.
