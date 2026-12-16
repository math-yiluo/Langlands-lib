# Points of the affine Lie scheme over arbitrary rings: proof

This module proves `Langlands.GroupScheme.Lie.VectorPointsStatement.{u}`, stated
in `Langlands.GroupScheme.Lie.VectorScheme`, as the theorem
`Langlands.GroupScheme.Lie.vectorPoints_spec`. The proof keeps the arbitrary
universe `u` of the statement and adds no hypothesis.

Let `R` be a commutative ring and `G` a group scheme over `Spec R` whose
structure morphism is affine. Write `C = identityCotangent G`. For a commutative
`R`-algebra `A`, the kernel `lieKernel G A` consists of the points of `G` over
the dual numbers of `A` that reduce to the identity. The functional
`kernelFunctional G A x : C →ₗ[R] A` of such a point `x` extends to the algebra
map `evaluation G A x : SymmetricAlgebra R C →ₐ[R] A`, and `vectorPoints G A x`
is the corresponding point of `vectorScheme G` with values in the spectrum of `A`.

## Results of the module

- `isAffineHom_vectorScheme` (instance): the structure morphism of
  `vectorScheme G` is affine.
- `vectorPoints_apply`: `vectorPoints G A x` is the image under `algSpec R` of
  the algebra map `evaluation G A x`.
- `evaluation_apply`: `evaluation G A x` is the symmetric-algebra extension
  `SymmetricAlgebra.lift (kernelFunctional G A x)`.
- `evaluation_ι` (simp): for every `m : C`, `evaluation G A x` takes the
  generator `SymmetricAlgebra.ι R C m` to `kernelFunctional G A x m`.
- `evaluation_smul_ι`: for every `a : A`, evaluation of `a • x` on a generator
  is `a` times evaluation of `x` on it.
- `kernelFunctional_tmul_D`: on the class `1 ⊗ dc` of the differential of a
  coordinate function `c`, the kernel functional is the coefficient of ε in the
  value of the point on `c`, that is `kernelDerivationEquiv G x c`.
- `kernelFunctional_naturality`: for an `R`-algebra map `f : A →ₐ[R] B`, the
  functional of the image of `x` under `lieKernelMap G f` is `f` composed with
  the functional of `x`.
- `evaluation_naturality`: for such `f`, evaluation at the image of `x` equals
  `f.comp (evaluation G A x)`.
- `vectorPoints_naturality`: for such `f`, the scheme point of the image of `x`
  is the composite of `(algSpec R).map (CommAlgCat.ofHom f).op` with
  `vectorPoints G A x`.

## Proof

1. *Affineness.* `vectorScheme G` is `(algSpec R).obj` of the symmetric
   algebra, and by Mathlib's `algSpec_obj_hom` its structure morphism is
   definitionally `Spec.map` of the algebra map of `R` into
   `functionAlgebra G`. A morphism between affine schemes is affine; the
   instance is Mathlib's `isAffineHom_of_isAffine` applied to this `Spec.map`.
2. *The spectrum formula.* `vectorPoints G A` is defined as `evaluation G A`
   followed by `fun f => (algSpec R).map (CommAlgCat.ofHom f).op`, so the
   formula holds by definition.
3. *Generators.* `evaluation G A x` is `SymmetricAlgebra.lift` of the kernel
   functional, so `SymmetricAlgebra.lift_ι_apply` gives `evaluation_ι`.
4. *Scaling.* `kernelFunctional G A` is `A`-linear, so `map_smul` turns the
   functional of `a • x` into `a • kernelFunctional G A x`, whose value at `m`
   is `a * kernelFunctional G A x m`. Combined with `evaluation_ι` on both
   sides this is `evaluation_smul_ι`.
5. *Naturality of the kernel functional.* `kernelFunctional G A` is
   `kernelDerivationLinearEquiv G` followed by the inverse of
   `identityCotangentHomEquiv G A`. Hence `identityCotangentHomEquiv G A`
   sends `kernelFunctional G A x` to the derivation of `x`, and evaluating at a
   coordinate function `c` with `identityCotangentHomEquiv_apply` gives
   `kernelFunctional_tmul_D`. To compare two functionals with values in `B`, it
   suffices, by injectivity of `identityCotangentHomEquiv G B` and
   `Derivation.ext`, to compare their values on the classes `1 ⊗ dc`. There
   `kernelFunctional_tmul_D` reduces both sides to the coefficient of ε, and
   `kernelDerivationEquiv_naturality` (`Lie.AffineCoordinates`) is the required
   equality.
6. *Naturality of evaluation.* Two algebra maps out of the symmetric algebra
   agree when they agree on the linear generators
   (`SymmetricAlgebra.algHom_ext`). On a generator `m`, `evaluation_ι` and
   step 5 give `f (kernelFunctional G A x m)` on both sides.
7. *Naturality of the scheme points.* By step 2 and step 6, the left side is
   `(algSpec R).map` of the opposite of `CommAlgCat.ofHom (f.comp (evaluation
   G A x))`. This opposite morphism is the composite of the opposites of
   `CommAlgCat.ofHom f` and `CommAlgCat.ofHom (evaluation G A x)`, so
   functoriality of `algSpec R` (`Functor.map_comp`) gives the right side.
8. *The statement.* `vectorPoints_spec` assembles the instance of step 1 and
   the lemmas of steps 2, 3, 4, 6 and 7 for arbitrary `R`, `G`, `A`, `x`, `B`
   and `f`.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Provenance

This is an internal derivation from the definitions in
`Langlands.GroupScheme.Lie.VectorScheme`, the universal properties of the
symmetric algebra and of Kähler differentials, the full faithfulness and
functoriality of `algSpec`, and the naturality
`kernelDerivationEquiv_naturality` of `Lie.AffineCoordinates`. The mathematical
origin of the statement, Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§1.1, is described in `Langlands/GroupScheme/Lie/VectorScheme.md`; this module
claims nothing beyond the statement it proves and the lemmas listed above.
