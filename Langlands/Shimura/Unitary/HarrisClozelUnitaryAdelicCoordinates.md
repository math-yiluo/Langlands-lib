# Adelic coordinates on the rational unitary group of a CM datum

Let `D : CentralSimpleUnitaryData E F A n` be a CM datum: `E` is a totally real number field, `F` a totally complex quadratic extension of `E`, and `A` an `F`-algebra with an involution of the second kind (`D.involution`, an involution of the `E`-algebra `A`). Assume moreover that `A` is a `ℚ`-algebra compatibly with `E` and `F`. Write `G₀ = D.rationalUnitaryGroupScheme` for the rational unitary group, a group scheme over `ℚ` whose points over a commutative `ℚ`-algebra `S` are the unitary units of `S ⊗_ℚ A` (`rationalUnitaryAffinePointsEquiv`). The module rewrites the adelic and rational points of `G₀` in terms of `A` over `E`. The statements over `𝔸_E` also take a `ℚ`-algebra structure on the adèles `𝔸_E` of `E` as an assumption.

## Tensor comparison

- `rationalTensorAdelesEquiv E A : 𝔸_ℚ ⊗_ℚ A ≃ₐ[ℚ] 𝔸_E ⊗_E A`, for an `E`-algebra `A`, is the composite of the balanced tensor identifications `𝔸_ℚ ⊗_ℚ A ≅ A ⊗_ℚ 𝔸_ℚ ≅ (A ⊗_E E) ⊗_ℚ 𝔸_ℚ ≅ A ⊗_E (E ⊗_ℚ 𝔸_ℚ)` with the Library's isomorphism `E ⊗_ℚ 𝔸_ℚ ≃ 𝔸_E` (`numberFieldAdeleTensorEquiv`). It follows the construction of `divisionTensorAdelesEquiv`, which is stated for a CM extension `E₀ ⊂ E` rather than for `ℚ ⊂ E`.
- `rationalTensorAdelesEquiv_tmul`: on pure tensors it is `x ⊗ a ↦ x ⊗ a`, where `x ∈ 𝔸_ℚ` is included in `𝔸_E` by `adeleInclusion`.
- `rationalTensorAdelesEquiv_changeCoefficients`: for `y ∈ ℚ ⊗_ℚ A`, the image of `y` in `𝔸_ℚ ⊗_ℚ A` goes to `1 ⊗ y`, where `y` is viewed in `A` through `ℚ ⊗_ℚ A ≅ A`. On a pure tensor `r ⊗ a` both sides equal `1 ⊗ r a`, by `adeleInclusion_diagonal`.
- `rationalTensorAdelesEquiv_baseChange` and `rationalTensorAdelesEquiv_symm_baseChange`: the comparison carries the scalar extension to `𝔸_ℚ` of the rational involution `D.rationalInvolution` to the scalar extension to `𝔸_E` of `D.involution`, and its inverse carries the latter to the former. The proof checks pure tensors.

## Adelic and rational points

- `unitaryAdelicEquiv D` is a group isomorphism from the adelic points `AdelicGroupPoints ℚ G₀` to the unitary subgroup of `(𝔸_E ⊗_E A)ˣ` for the scalar extension of `D.involution`, that is, the units `x` with `x s(x) = 1`. It is `rationalUnitaryAffinePointsEquiv` over `𝔸_ℚ`, followed by the comparison. The comparison and its inverse preserve unitarity because they intertwine the involutions. `unitaryAdelicEquiv_val` records its value.
- `rationalLid_baseChange` and `rationalLid_symm_involution`: under `ℚ ⊗_ℚ A ≅ A` (`Algebra.TensorProduct.lid`), the scalar extension of the rational involution corresponds to `D.involution`.
- `unitaryRationalEquiv D` is a group isomorphism from the rational points `RationalGroupPoints ℚ G₀` to the unitary subgroup `D.involution.unitary` of `Aˣ`. It is `rationalUnitaryAffinePointsEquiv` over `ℚ`, followed by `ℚ ⊗_ℚ A ≅ A`.
- `unitaryAdelicEquiv_rational`: for a rational point `q` with coordinates `g = unitaryRationalEquiv D q`, the adelic coordinates of its image `AdelicGroupPoints.rational ℚ G₀ q` are `1 ⊗ g` (`baseChangeUnit`). The proof uses the naturality of `rationalUnitaryAffinePointsEquiv` for `ℚ → 𝔸_ℚ` and `rationalTensorAdelesEquiv_changeCoefficients`.
- `mem_rationalSubgroup_iff_unitaryAdelicEquiv`: an adelic point lies in the rational subgroup `AdelicGroupPoints.rationalSubgroup ℚ G₀` exactly when its adelic coordinates are `1 ⊗ g` for some unitary unit `g` of `A`.

## Use

The unitary conjugacy classes in an adelic conjugacy class of `A` are described in the coordinates `(𝔸_E ⊗_E A)ˣ` with the scalar extension of the involution (`HarrisClozelRegularGramObstruction`, `exists_rational_unitaryConjugate_of_regularNorm`). Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*, Publications mathématiques de l'IHÉS 73 (1991), §4.2, (4.4)–(4.5), printed p. 122, writes the stable orbital integral at a regular elliptic element `γ` as a sum over the classes of the adelic unitary group that are stably conjugate to `γ` at every place. This module provides the identification of the adelic points of `G₀` with those coordinates. The identifications are algebraic; the module says nothing about topologies or measures.
