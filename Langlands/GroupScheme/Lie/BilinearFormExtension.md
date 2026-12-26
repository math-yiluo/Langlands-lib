# Extension of scalars and Galois descent for bilinear forms on Lie algebras

This module concerns an affine group scheme `G` locally of finite type over a field `k`
(`[IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]`). It imposes no smoothness,
connectedness, reductivity or characteristic hypothesis. The Lie algebra of `G` with
coefficients in a commutative `k`-algebra `A` is `Additive (lieKernel G A)`, and
`lieKernelMapLinear G f` is the semilinear map induced by a `k`-algebra map `f : A →ₐ[k] A'`.

## Declarations

- `lieCoordinateBasis G A`: the `A`-basis of `Additive (lieKernel G A)` indexed by
  `Fin (Module.finrank k (Additive (lieKernel G k)))` whose coordinates are the natural finite
  coordinates `(finiteCoordinates G).equiv (CommAlgCat.of k A)` (`lieCoordinateBasis_repr_apply`).
  The coordinates are natural in `A` (`lieCoordinateBasis_repr_map`), so every change of coefficients
  carries basis vectors to basis vectors (`lieKernelMapLinear_lieCoordinateBasis`).
- `gram B`: the Gram matrix of a bilinear form `B` on `Additive (lieKernel G k)` in
  `lieCoordinateBasis G k`.
- `formExtension B A`: the bilinear form on `Additive (lieKernel G A)` whose Gram matrix in
  `lieCoordinateBasis G A` is the image of `gram B` under `algebraMap k A`
  (`toMatrix_formExtension`, `formExtension_lieCoordinateBasis`).
- `formExtension_map`: for `f : A →ₐ[k] A'`, the extension over `A'` evaluated on
  `lieKernelMapLinear G f x` and `lieKernelMapLinear G f y` is `f` applied to the extension over
  `A` evaluated on `x` and `y`.
- `formExtension_self`: `formExtension B k = B`. Hence `formExtension_base`: on vectors
  extended from `k` along `Algebra.ofId k A`, the extension takes the value
  `algebraMap k A (B x y)`.
- `formExtension_isSymm`: the extension of a symmetric form is symmetric. Conversely
  (`isSymm_of_formExtension`), over a nontrivial algebra a form with symmetric extension is
  symmetric.
- `formExtension_nondegenerate_iff`: over a field `L` containing `k`, the extension is
  nondegenerate if and only if `B` is. Both sides say that the determinant of the Gram matrix is
  nonzero (`LinearMap.BilinForm.nondegenerate_iff_det_ne_zero`), and `algebraMap k L` is injective
  and commutes with determinants.
- `formExtension_injective`: over a nontrivial algebra, `B ↦ formExtension B A` is injective.
- `formExtension_adjoint_base`: if `B` is invariant under the adjoint action `adjoint G k g` of
  every rational point `g : Lie.AffinePoints G k`, then `formExtension B A` is invariant under
  `adjoint G A (Lie.affineMap G (Algebra.ofId k A) g)`.
  `adjoint_invariant_of_formExtension` is the converse over a nontrivial algebra. Both use the
  naturality of the adjoint action (`adjoint_naturality`). The first also uses that the extended
  basis vectors form a basis over `A`.
- `exists_formExtension_eq_of_galois` (Galois descent): let `L / k` be a Galois extension, not
  necessarily finite. If a bilinear form `D` on `Additive (lieKernel G L)` satisfies
  `D (σ x) (σ y) = σ (D x y)` for every `σ : L ≃ₐ[k] L`, where `σ` acts on the Lie algebra by
  `lieKernelMapLinear G σ.toAlgHom`, then `D = formExtension B L` for some `B` over `k`. By
  `formExtension_injective`, this `B` is unique.

## Proof of the descent

The basis vectors `lieCoordinateBasis G L i` are fixed by every `σ`
(`lieKernelMapLinear_lieCoordinateBasis`), so the hypothesis makes each value
`D (lieCoordinateBasis G L i) (lieCoordinateBasis G L j)` fixed by the Galois group. Mathlib's Galois
fixed-field theorem for possibly infinite extensions (`InfiniteGalois.mem_range_algebraMap_iff_fixed`)
puts it in the image of `k`. The form `B` with these preimages as Gram matrix has extension equal
to `D` on all pairs of basis vectors, hence equal to `D`.

## Provenance (internal)

Extension of scalars of a bilinear form and Galois descent of vector spaces with additional
structure are standard linear algebra. The module builds them in the
coordinates `finiteCoordinates G` on the Lie algebra, following the descent of Lie vectors in
`Langlands.GroupScheme.Lie.GaloisFixedDescent`.
