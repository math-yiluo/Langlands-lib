# The Fourier kernel on a fibre is a lisse line

Module `Langlands.Correspondence.Laumon.FourierKernelLine`.

For a finite field `k`, an additive character `ψ` and a global function `f` on a scheme `X` over
`k`, `Lψ(f) = condensedArtinSchreierSheafOf 𝐐 k X (condensedFourierCharacter k ℓ ψ) f` is the
Artin–Schreier sheaf of `f`. It is a module object over the condensed ring `𝐐 = ℚ̄_ℓ` on the
pro-étale site of `X` (weil-conjectures, module
`WeilConjectures.AlgebraicGeometry.CondensedArtinSchreier`). This module shows that `Lψ(f)` is a
flat lisse sheaf of rank one, trivial at every geometric point. It also identifies the fibre
kernel `Lψ(a x)` on the affine line with `Lψ(f)` for `f = a x`. These are the properties of the
kernel used by G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Publ. Math. IHÉS 65 (1987), proof of Proposition (2.3.1.1), pp. 158–159,
where the kernel restricted to a fibre of `A × A'` is a lisse sheaf of rank one on `A`.

`E = adicSheafEquivCondensedMod ℓ X` is the equivalence between `ℓ`-adic sheaves on `X` and module
objects over `𝐐` on `X`. `Mod.regular Λ[X]` is the regular module.

## Modules that are locally the regular module

In the namespace `AlgebraicGeometry.ProEtale`, for a module object `M` over `Λ[X]` and a pro-étale
cover `U` of `X` with `(U.f i)^*M ≅ Mod.regular Λ[U.X i]` for every piece:

* `isLocallyFree_of_cover_regular`: `M` is locally free (of rank one on the pieces).
* `finrank_geometricStalkFunctor_inverse_obj_comp_of_iso_regular`: for one morphism `f : V ⟶ X`
  with `f^*M ≅ Mod.regular Λ[V]` and every point `s : Spec K ⟶ V` with values in a field, the
  stalk of `E⁻¹M` at `s ≫ f` has dimension `1`. The pullback of `E⁻¹M` along `f` is the unit
  `ℓ`-adic sheaf (`upperStarCondensedModInverseIso`, `adicSheafEquivCondensedModUnitIso`), whose
  stalks are lines (`finrank_geometricStalkFunctor_unit`); all three are in weil-conjectures.
* `finrank_geometricStalkFunctor_inverse_obj_of_cover_regular`: if `X` is irreducible, the stalk
  of `E⁻¹M` at every point `s : Spec K ⟶ X` with `K` algebraically closed has dimension `1`.

  Proof: `E⁻¹M` is lisse (`isAdicLisseSheaf_inverse_obj_of_isLocallyFree`, module
  `CondensedLisseVanishing`). On an irreducible scheme, the stalk of a lisse sheaf at any
  geometric point has the dimension of its stalk at any point with values in an algebraically
  closed field (`IsAdicLisseSheaf.finrank_geometricStalkFunctor_eq`, weil-conjectures).
  Pro-étale covers are jointly surjective (`Scheme.instJointlySurjectivePrecoverage`), so some
  piece `U.X i` has a point `y` over the image of `s`. Compare with the geometric point at an
  algebraic closure of the residue field of `y`, which factors through `U.f i`.
* `nonempty_upperStar_iso_unit_of_cover_regular`: if `X` is irreducible, then `s^*M ≅ 𝟙` for every
  point `s : Spec K ⟶ X` with `K` algebraically closed.

  Proof: over an algebraically closed field, a lisse `ℓ`-adic sheaf is a finite direct sum of
  copies of the unit (`IsAdicLisseSheaf.exists_iso_biproduct_of_isAlgClosed`, weil-conjectures).
  The number of copies is the stalk dimension, which is `1` by the previous result.

## Artin–Schreier sheaves

`X` is a scheme over a finite field `k`, `ψ : k → ℚ̄_ℓ` an additive character, `f : Γ(X, ⊤)`.

* `exists_cover_condensedArtinSchreierSheafOf_iso_regular`: there is a pro-étale cover of `X` on
  whose pieces `Lψ(f)` pulls back to the regular module.
* `condensedArtinSchreierSheafOf_flat`: `Lψ(f)` is flat, since `Lψ(f) ⊗ Lψ⁻¹(f) ≅ Mod.regular`
  (`ObjectProperty.flat_of_tensorIso`, weil-conjectures).

  Both results are clauses of the degree-`q` condensed branch of `Etale.prop_kernel_lisse`
  (weil-conjectures, module `WeilConjectures.AlgebraicGeometry.FourierKernelLisse`). Its
  hypotheses hold here: `card k` is invertible in `ℚ̄_ℓ`, and `ℚ̄_ℓ` is an admissible
  coefficient.
* `isAdicLisseSheaf_condensedArtinSchreierSheafOf`: `E⁻¹Lψ(f)` is lisse.
* `finrank_geometricStalkFunctor_condensedArtinSchreierSheafOf`: for `X` irreducible, the stalk of
  `E⁻¹Lψ(f)` at every point with values in an algebraically closed field has dimension `1`.
* `nonempty_upperStar_condensedArtinSchreierSheafOf_iso_unit`: for `X` irreducible,
  `s^*Lψ(f) ≅ 𝟙` for every point `s : Spec K ⟶ X` with `K` algebraically closed.

These three follow from the cover and the general results above. They are stated for an
arbitrary scheme `X` over `k`, and the next section takes `X` to be the affine line
`(fourierLine k).left`.

## The fibre kernel

`k` is a finite field with `char k ≠ ℓ`, `a ∈ k`, and `fourierFibreKernel k ℓ ψ a` is the kernel
`Lψ(a x)` on the affine line `A = (fourierLine k).left`, a bounded constructible complex.
`linearFunction k a` is the function `a x` on `A`.

* `nonempty_fourierFibreKernel_obj_iso_fourierLine`: `Lψ(a x)` is isomorphic to the
  Artin–Schreier sheaf of `a x` on `A` placed in degree `0`. This is
  `nonempty_fourierFibreKernel_obj_iso` (module `FourierFibreProof`), stated with the scheme
  written as `(fourierLine k).left`.
* `nonempty_curveCohomologySheaf_fourierFibreKernel_zero_iso`: `𝓗⁰` of the fibre kernel is
  `E⁻¹` of that Artin–Schreier sheaf. The homology in degree `0` of a module placed in degree
  `0` is the module itself (`DerivedCategory.singleFunctorCompHomologyFunctorIso`).
