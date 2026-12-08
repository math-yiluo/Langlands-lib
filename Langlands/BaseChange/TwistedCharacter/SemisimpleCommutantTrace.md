# The trace form on the commutant of a semisimple matrix

Let `F` be a field and `X ∈ M_n(F)` a semisimple matrix (`IsSemisimpleMatrix X`, in
`MatrixSemisimplicity`: its action on column vectors is semisimple). The module shows that the
trace form `(C, Y) ↦ tr(C Y)` restricted to the commutant `{Y | X Y = Y X}` is nondegenerate when
`F` is perfect.

## Results

- `exists_isCompl_ker_le_range`: for a semisimple endomorphism `f` of a finite-dimensional
  space, the kernel has an `f`-invariant complement `q` (`Module.End.isSemisimple_iff`), and
  `q` lies in the range of `f`. The restriction of `f` to `q` is injective because
  `q ∩ ker f = 0`, hence surjective onto `q`.
- `aeval_mulRight_apply`: a polynomial in right multiplication by `a` is right multiplication by
  the polynomial in `a`.
- `isSemisimple_mulLeft`, `isSemisimple_mulRight`: left and right multiplication by `X` on
  `M_n(F)` are semisimple, since the minimal polynomial of `X` is squarefree
  (`Module.End.IsSemisimple.minpoly_squarefree`, `Matrix.minpoly_toLin'`) and annihilates them
  (`Module.End.isSemisimple_of_squarefree_aeval_eq_zero`).
- `matrixCommutator F X` is the commutator map `ad X : Y ↦ X Y - Y X`
  (`matrixCommutator_apply`). Its kernel is the commutant of `X`
  (`mem_ker_matrixCommutator_iff`). Over a perfect field it is semisimple
  (`isSemisimple_matrixCommutator`), as the difference of the commuting semisimple maps of left
  and right multiplication (`Module.End.IsSemisimple.sub_of_commute`).
- `eq_zero_of_trace_mul_eq_zero`: over a perfect field, if `C` commutes with `X` and
  `tr(C Y) = 0` for every `Y` commuting with `X`, then `C = 0`.

## Proof of the main result

Write `M_n(F) = ker(ad X) ⊕ q` with `q` inside the range of `ad X`. For `C` in the commutant
and any `W`,

`tr(C (X W - W X)) = tr(X C W) - tr((C W) X) = 0`,

using `C X = X C` and `tr(A B) = tr(B A)`. So `tr(C Z) = 0` for every `Z`, by the hypothesis on
the kernel component and this identity on the range component. Then `C = 0`
(`Matrix.ext_iff_trace_mul_right`).

## Use

The centralizer of a semisimple element of a product of general linear groups is the unit group
of a product of such commutants. Nondegeneracy of the trace form on them is the hypothesis
needed to normalize centralizer Haar measures by self-dual measures of the trace form, for
example in the comparison of ordinary and twisted orbital integrals at singular semisimple
elements in unramified base change.
