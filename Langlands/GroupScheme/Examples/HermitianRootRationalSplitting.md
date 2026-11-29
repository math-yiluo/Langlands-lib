# The splitting of the weighted Hermitian scheme on extended rational points

Let `L/k` be a separable quadratic extension. Let `G = HermitianRoot.SchemeModel.groupScheme k L H w hw`
be the weighted Hermitian special unitary group scheme over `k`. The splitting
`HermitianRoot.SchemeModel.splittingIso : G_L ≅ SL(Index Middle)` identifies its scalar
extension to `L` with the special linear group. On test points it takes the first factor of
the quadratic tensor splitting `L ⊗_k R ≅ R × R` entrywise
(`HermitianRoot.SchemeModel.basePointsEquiv`).

A rational point `y` of `G` has two matrices over `L`:

* its matrix `rationalMatrixEquiv y` in the determinant-one isometry group of the Hermitian form
  (`HermitianRoot.SchemeModel.rationalMatrixEquiv`);
* the matrix in `SL(Index Middle)(L)` of its scalar extension `y_L`
  (`GaloisPointComparison.rationalExtend`) under the splitting.

This module proves that the two agree: extending a rational point to `L` and splitting it does
not change its matrix.

## Declarations

* `rationalTestMap k L`: the morphism of `k`-test schemes from `Spec L` (the identity test over
  `Spec L`, viewed over `Spec k` by `scalarBaseMap k L`) to the base affine test
  `SU3Root.SchemeModel.baseAffineTest k`. Its underlying morphism is `scalarBaseMap k L`.
* `coefficientSplit_tensorMap_rationalTestMap`: for every coefficient `m` in the tensor algebra
  `L ⊗_k Γ(Spec k)` of the base affine test, restrict `m` along `rationalTestMap`, take its first
  split coefficient over `Spec L`, and evaluate in `L` by `Scheme.ΓSpecIso`. The result is
  `SU3Root.SchemeModel.rationalCoefficientEquiv k L m`.
* `baseChangePointsEquiv_rationalExtend`: the point of `G` over `Spec L → Spec k` that
  corresponds to the scalar extension `y_L` is the restriction of
  `GaloisPointComparison.rationalCoeffEquiv k G y` along `rationalTestMap`.
* `basePointsEquiv_rationalExtend`: for every rational point `y` and all indices `a, b`, the
  `(a, b)` entry of `basePointsEquiv` at `y_L`, evaluated in `L`, is the `(a, b)` entry of
  `rationalMatrixEquiv y`.

## Proofs

`coefficientSplit_tensorMap_rationalTestMap`: both sides are ring homomorphisms from the
tensor algebra of the base affine test to `L`. That algebra is identified with `L` as an
`L`-algebra by `rationalCoefficientEquiv`, so every element `m` is `algebraMap L _ (e m)` with
`e = rationalCoefficientEquiv k L`. It therefore suffices to show that the left side sends
`algebraMap L _ l` to `l`. The tensor restriction `SpecialLinear.WeilRoot.tensorMap` is an
`L`-algebra map, so it fixes `l ⊗ 1`. The first factor of `QuasiSplitUnitary.tensorSplit` at
`l ⊗ 1` is `algebraMap L Γ(Spec L) l` (`QuasiSplitUnitary.tensorSplit_tmul`). For the identity
test this is `(Scheme.ΓSpecIso L).inv l`, which `Scheme.ΓSpecIso` evaluates back to `l`.

`baseChangePointsEquiv_rationalExtend` compares the underlying morphisms of schemes:
`GroupScheme.baseChangePointsEquiv_left`, `GaloisPointComparison.rationalCoeffEquiv_left` and
`GaloisPointComparison.rationalExtend_fst` reduce both sides to `scalarBaseMap k L ≫ y.left`.

`basePointsEquiv_rationalExtend` unfolds the entry by `basePointsEquiv_apply`. It rewrites
the base-change point by `baseChangePointsEquiv_rationalExtend` and the restricted tensor matrix
by `HermitianRoot.SchemeModel.pointsEquiv_naturality`, then applies
`coefficientSplit_tensorMap_rationalTestMap` entrywise. Unfolding `rationalMatrixEquiv`
(`HermitianRoot.specialUnitaryRingEquiv_val`) gives the same entry of `rationalMatrixEquiv y`.

This is a derived comparison of existing Library constructions, with no literature assertion of
its own. Mathematically it says that the splitting `G_L ≅ SL_n` restricts on `G(k) ⊂ G(L)` to
the matrix realization of `G(k)` as a unitary group over `L`.
