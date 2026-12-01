# The restriction of an extension by zero

The module `Langlands.Correspondence.Laumon.ZeroExtensionPullbackProof` proves
`Langlands.Henniart.Laumon.ZeroExtensionPullbackStatement` of the module
`Langlands.Correspondence.Laumon.FourierZeroExtensionInputs`, as the theorem
`Langlands.Henniart.Laumon.zeroExtensionPullback`.

Let `X` be a scheme of finite type and separated over a finite field `k`, `ℓ` a prime different
from the characteristic of `k`, `U` an open of `X` with inclusion `j : U → X`, `F` a lisse
`ℓ`-adic sheaf on `U`, and `h : T → U` any morphism of schemes. Let `j_!F` be the extension by
zero of `F`, viewed as a bounded constructible complex on `X` (`zeroExtendedLisse`), and
`𝓗ⁿ(j_!F)` its cohomology sheaves (`curveCohomologySheaf`). The statement says:

1. `(j ∘ h)^* 𝓗ⁿ(j_!F) = 0` for every `n ≠ 0`;
2. `(j ∘ h)^* 𝓗⁰(j_!F) ≅ h^* F`.

This is the standard fact that `j_!F` is concentrated in degree `0` and restricts to `F` on
`U`. The derivation of Laumon's Corollaire (2.3.1.3) (G. Laumon, *Transformation de Fourier,
constantes d'équations fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987),
p. 159) uses it for `X = 𝔸¹_k`, `U = 𝔾_m` and `T` the punctured henselian trait at `∞`
(`puncturedEnd k .infinity`, mapped to `𝔾_m` by `puncturedEndToGm`). There it identifies the
local monodromy at `∞` of `j_!F` with that of `F`.

## Contents

| Declaration | Content |
| --- | --- |
| `adicUpperStarInverseLowerShriekIso` | for an open immersion `ι : U → X`, a morphism `h : T → U` and a module object `N` over the condensed `ℓ`-adic coefficient ring of `U`: `(ι ∘ h)^* E_X⁻¹(ι_! N) ≅ h^* E_U⁻¹(N)` |
| `zeroExtensionPullback` | `ZeroExtensionPullbackStatement` |

Here `E` is the equivalence `AlgebraicGeometry.ProEtale.adicSheafEquivCondensedMod` between
`ℓ`-adic sheaves and module objects over the condensed coefficient ring, from weil-conjectures,
and `ι_!` is the extension by zero of module objects (`openImmersionLowerShriek`).

## Proofs

- **`adicUpperStarInverseLowerShriekIso`.** It composes three isomorphisms, all from
  weil-conjectures:
  - `(ι ∘ h)^* ≅ h^* ∘ ι^*` on `ℓ`-adic sheaves (`adicUpperStarComp`);
  - `ι^* ∘ E_X⁻¹ ≅ E_U⁻¹ ∘ ι^*`, the compatibility of `E⁻¹` with pullbacks
    (`upperStarCondensedModInverseIso`);
  - `ι^* ι_! N ≅ N`, the inverse of the unit of the adjunction `ι_! ⊣ ι^*`
    (`openImmersionLowerShriekUpperStarAdjunction`). The unit is an isomorphism because the left
    adjoint `ι_!` is full and faithful (`full_openImmersionLowerShriek`,
    `faithful_openImmersionLowerShriek`).
- **`zeroExtensionPullback`.** Let `M = E_U(F)`. By definition `j_!F` is the image of the
  complex `M[0]` (`DerivedCategory.singleFunctor _ 0`) under the derived functor of the exact
  functor `j_!`, and `𝓗ⁿ(j_!F) = E_X⁻¹(Hⁿ(j_!(M[0])))`. Since `j_!` is exact, `Hⁿ` commutes with
  it (`Functor.mapDerivedCategoryHomologyFunctorIso`, weil-conjectures), so
  `𝓗ⁿ(j_!F) ≅ E_X⁻¹(j_! Hⁿ(M[0]))`. With `adicUpperStarInverseLowerShriekIso` this gives, for
  every `n`,
  `(j ∘ h)^* 𝓗ⁿ(j_!F) ≅ h^* E_U⁻¹(Hⁿ(M[0]))`.
  - For `n ≠ 0`, `Hⁿ(M[0]) = 0`, since `M[0]` is both `≥ 0` and `≤ 0` in the derived category
    (`DerivedCategory.isZero_of_isGE`, `DerivedCategory.isZero_of_isLE`). Its image under the
    additive functors `E_U⁻¹` and `h^*` is zero.
  - For `n = 0`, `H⁰(M[0]) ≅ M` (`DerivedCategory.singleFunctorCompHomologyFunctorIso`) and
    `E_U⁻¹(M) = E_U⁻¹(E_U(F)) ≅ F` (the unit isomorphism of the equivalence `E_U`). So
    `(j ∘ h)^* 𝓗⁰(j_!F) ≅ h^* F`.
