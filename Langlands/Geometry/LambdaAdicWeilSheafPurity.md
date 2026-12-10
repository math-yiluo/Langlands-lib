# Transport of pointwise purity to the Weil sheaf of a lisse reduction system: proof

This module proves the proposition
`Langlands.Geometry.LambdaAdicWeilSheaf.PointwisePurityTransportStatement` of
`Langlands.Geometry.LambdaAdicWeilSheaf`:

```
theorem Langlands.Geometry.LambdaAdicWeilSheaf.pointwisePurityTransport :
    PointwisePurityTransportStatement.{u, wX, wY, wR}
```

Let `k` be a finite field, `X₀` separated of finite type over `k` with geometric fibre `X̄` over
`k̄ = AlgebraicClosure k`, `P` a presentation of `K` in `ℚ̄_ℓ`, `D` comparison data, `L` a lisse
reduction system on `X₀` and `W : WeilSheafData X₀ D L` data satisfying the stalk compatibility
(S) at closed points, `WeilSheafData.ClosedPointStalkFrobenius`. If `L` is pointwise pure of
weight `w` (`IsPointwisePure` with `pr` the projection `p : X̄ ⟶ X₀` and `s` the structure
morphism of `X̄` over `k̄`), then for every `ι : ℚ̄_ℓ →+* ℂ` the Weil sheaf `F = W.weilSheaf` is
punctually `ι`-pure of weight `w` (`WeilSheaf.IsPunctuallyPureOfWeight`): for every closed point
`x` of `X₀` and every eigenvalue `α` of the Frobenius `(F.stalk x).frobeniusEnd`,
`‖ι α‖ = |κ(x)| ^ (w / 2)`.

## Sources

Weights and punctual purity are those of P. Deligne, *La conjecture de Weil. II*, Publ. Math.
IHÉS 52 (1980), §§1.2.1–1.2.2, printed p. 153; the Frobenius at a closed point and Weil sheaves
are those of §§1.1.7–1.1.14, pp. 150–153 (source ID `deligne-1980-weil-ii`). The statement page
`LambdaAdicWeilSheaf.md` explains how `WeilSheafData`, (S) and the statement encode these.
Mathematically, the argument is that at a closed point `x` of degree `d` the Frobenius of the
stalk of `F` is, by (S), the local operator of the `d`-th power of the Frobenius at a geometric
point over `x` fixed by it, whose eigenvalues pointwise purity controls; the Lean proof follows
this through the comparison isomorphisms that (S) and `stalkOperator` provide.

## The proof

Fix `ι`, a closed point `x` of degree `d = (X₀ ↘ Spec k).degreeOver x` and an eigenvalue `α` of
`(F.stalk x).frobeniusEnd`.

1. *The lift and the fixed point.* `d > 0` (`Scheme.Hom.degreeOver_ne_zero`). The lift is
   `Fj = Φᵈ`, the `d`-th power of the Frobenius `geometricFiberFrobenius` of `X̄` as a morphism over
   `k̄` (`End.asHom_pow_comp_of_comp_eq`); it lifts the `d`-th power of the model Frobenius of `X₀`
   (`End.asHom_pow_comp_eq_comp_asHom_pow`). The geometric point is the package's chosen point
   `s_x = geometricFiberPointOfFinitePoint x` over `x`. It is a section of `X̄ ⟶ Spec k̄`
   (`geometricFiberPointOfFinitePoint_comp_toAlgebraicClosure`) and `Φᵈ` fixes it
   (`geometricFiberPointOfFinitePoint_comp_frobenius_pow`): `Φᵈ` is the `d`-th power of the
   geometric Galois Frobenius followed by the `(e · d)`-th iterate of the absolute Frobenius, where
   `|k| = pᵉ`; the first moves `s_x` by the `d`-th power of the geometric Frobenius of `Spec k̄`
   (`geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow`), the absolute Frobenius
   commutes with `s_x`, and the two Frobenius maps of `Spec k̄` cancel
   (`specGeometricFrobenius_pow_hom_comp_iterateFrobenius`). So `s_x` is a point of
   `fixedPoints s (𝟙 X̄) (𝟙 X̄) Fj`, and it lies over `x`
   (`geometricFiberPointOfFinitePoint_comp_geometricFiberProj_base`).
2. *Applying (S).* (S) with `j = d`, the lift `Φᵈ`, the point `s_x` and `x` gives a linear
   isomorphism `e` from the derived stalk at `s_x` of the derived carrier to `F.stalk x` with
   `e ∘ stalkOperator = Frob_x ^ (d / d) ∘ e`. Since `d / d = 1`, `α` is an eigenvalue of
   `stalkOperator` (`hasEigenvalue_of_linearEquiv_comp_eq`).
3. *Unwinding `stalkOperator`.* By definition `stalkOperator = c.hom ≫ M ≫ c.inv`, where `M` is
   `extendedLambdaModules P` applied to the local operator `localOperator φ (𝟙 _) s_x` of the
   pulled-back system `S = L ⋙ p^*` with Frobenius structure `φ` from
   `fibreFrobeniusCoefficient`, and `c` is the composite of the isomorphisms `W.iso`,
   `D.stalkIso` and `stalkDiagramIso`. Hence `α` is an eigenvalue of `M`
   (`hasEigenvalue_of_iso_conj`). `extendedLambdaModules P` is `lambdaModules K`, then
   `ModuleCat.extendScalars P.embedding`, then `ModuleCat.uliftFunctor`; removing the `ULift`
   by `ULift.moduleEquiv` and unfolding `extendScalars` (`hasEigenvalue_extendScalars_map`),
   `α` is an eigenvalue of `A ⊗ ℚ̄_ℓ`, where `A = (limMap lo).hom.baseChange K` is the operator on
   `K ⊗ lim_n (S_n)_{s_x}` and the base change is along `P.embedding : K →+* ℚ̄_ℓ`.
4. *Finite dimension.* The stalk `F.stalk x` is a `FrobeniusModule`, hence finite-dimensional
   over `ℚ̄_ℓ`. Transporting this along `e`, `c` and `ULift.moduleEquiv`, the space
   `ℚ̄_ℓ ⊗[K] (K ⊗ lim_n (S_n)_{s_x})` is finite-dimensional over `ℚ̄_ℓ`
   (`finiteDimensional_extendScalars_obj`), so `K ⊗ lim_n (S_n)_{s_x}` is finite-dimensional over
   `K` by faithfully flat descent (`finiteDimensional_of_baseChange`, from
   `Module.Finite.of_finite_tensorProduct_of_faithfullyFlat`).
5. *Passing to `ℂ`.* In finite dimension, the eigenvalues of a base change are the roots of the
   mapped characteristic polynomial (`Module.End.hasEigenvalue_iff_isRoot_charpoly`,
   `LinearMap.charpoly_baseChange`). So `ι α` is an eigenvalue of `A ⊗ ℂ`, the base change along
   `ι ∘ P.embedding : K →+* ℂ` (`hasEigenvalue_baseChange_comp`).
6. *Purity.* This operator is the one in `IsPointwisePure` for `j = d`, `Fj = Φᵈ`, the fixed point
   `s_x` and the embedding `ι ∘ P.embedding`. So pointwise purity says that `ι α` is a Weil number
   of weight `w` for `|k|ᵈ`. `IsWeilNumber.hasComplexWeight` gives
   `‖ι α‖ = (|k|ᵈ) ^ (w / 2)`, and `|k|ᵈ` is `residueCard x` by definition.

## Helper lemmas

The module also proves the following general lemmas, used above:

- `hasEigenvalue_of_linearEquiv_comp_eq`: if `e ∘ f = g ∘ e` for a linear isomorphism `e`, every
  eigenvalue of `g` is an eigenvalue of `f`.
- `hasEigenvalue_of_iso_conj`: if `f = c.hom ≫ g ≫ c.inv` for an isomorphism `c` in `ModuleCat R`,
  every eigenvalue of `f` is an eigenvalue of `g`.
- `hasEigenvalue_baseChange_comp`: for `A` on a finite-dimensional `K`-space and field maps
  `e : K →+* L`, `ι : L →+* C`, if `α` is an eigenvalue of `A ⊗_e L`, then `ι α` is an eigenvalue of
  `A ⊗_{ι ∘ e} C`.
- `finiteDimensional_of_baseChange`: `V` is finite-dimensional over `K` if `L ⊗[K] V` is
  finite-dimensional over a field `L ⊇ K`.
- `hasEigenvalue_extendScalars_map`, `finiteDimensional_extendScalars_obj`: restatements of
  eigenvalues and finite-dimensionality for `ModuleCat.extendScalars f`, which is the base change
  along `f.toAlgebra` by definition.
- `specGeometricFrobenius_pow_hom_comp_iterateFrobenius`,
  `geometricFiberPointOfFinitePoint_comp_toAlgebraicClosure` and
  `geometricFiberPointOfFinitePoint_comp_frobenius_pow`: the facts about `s_x` in step 1. The
  second is
  `AlgebraicGeometry.Scheme.Hom.geometricFiberPointOfFinitePoint_comp_geometricFiberToAlgebraicClosure`
  of the `weil-conjectures` package (module `WeilConjectures.WeilSheaf.BoundaryStrictHenselization`,
  commit `a25955cde4f85f67bef3149a6efc3efe20c22132`), which this module does not import; it is
  proved here in the same way.

## Implementation notes

The module repeats the preamble of `Langlands.Geometry.LambdaAdicWeilSheaf` (the erased
instances, `CategoryTheory.Obj` and the local derived-category instance) so that its terms agree
with those of the statement. The theorem uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.
