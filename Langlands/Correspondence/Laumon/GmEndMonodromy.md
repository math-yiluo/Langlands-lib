# Monodromy of lisse sheaves on `𝔾_m` at the ends

Module `Langlands.Correspondence.Laumon.GmEndMonodromy`, namespace `Langlands.Henniart.Laumon`.
It compares the monodromy of a lisse sheaf `F` on `𝔾_m` at the geometric point
`gmEndPoint k e` with the field monodromy of its pullback to the punctured end trait at `e`. It
also transports the action of cover kernels between geometric points.

## Local monodromy

- `gmEndStalkEquiv k ℓ e F` identifies the stalk of `F` at `gmEndPoint k e` with the stalk of
  `F.upperStar ℓ (puncturedEndToGm k e)` at `fieldGeometricPoint (endField k) (endGenericClosure k)`
  (weil-conjectures's `upperStarStalkLinearEquiv`).
- `gmEndStalkEquiv_gmLocalMonodromy` and `gmEndStalkEquiv_symm_fieldMonodromy`: under this
  identification, `gmLocalMonodromy k e σ` acts as the field monodromy of `σ`. The proof is the
  compatibility `isCompatible_universalLisseMonodromy` of the universal monodromies with
  `puncturedEndToGm k e`. `gmLocalMonodromy k e σ` is by definition the image of
  `fieldGaloisToAut σ` under `pullbackPathHom`.
- `localMonodromyEquivOfStalkEquiv` (with the pointwise form
  `localMonodromyEquivOfStalkEquiv_aux`): let `θ` identify the stalk at `gmEndPoint k e` with `V`,
  carrying the monodromy to `V ∘ r` for a retraction `r` of `gmLocalMonodromy k e`. Then the field
  monodromy of the pullback to the punctured end trait is equivalent to `V`.
- `stalkEquiv_of_localMonodromyEquiv` is the converse direction on the image of
  `gmLocalMonodromy k e`. An equivalence of the field monodromy with `V` gives a stalk
  identification carrying `gmLocalMonodromy k e σ` to `V σ`.

## Paths

The fibre functors at two geometric points of a connected scheme are isomorphic. A path
`γ : fiber t' ≅ fiber t` conjugates `π₁(Y, t')` onto `π₁(Y, t)` (Mathlib's
`CategoryTheory.Aut.autMulEquivOfIso`).

- `autMulEquivOfIso_mem_coverKernel`: conjugation by `γ` carries `coverKernel t' P` into
  `coverKernel t P`.
- `monoLinear_symm_monoLinear` and `rep_autMulEquivOfIso`: for a monodromy `M`, transport along
  `γ` intertwines the monodromy of `g` at `t'` with that of its conjugate at `t`.
- `rep_eq_self_of_autMulEquivOfIso`: if the conjugate acts trivially at `t`, then `g` acts
  trivially at `t'`.

## Tameness at the opposite end

`isTameLisseAt_opposite_of_coverKernel`: let the kernel of the quotient classifying the covers
tame at `e.opposite` act trivially on the stalk at `gmEndPoint k e`. Then `F` is tame at
`e.opposite` (`IsTameLisseAt`). A wild inertia element at `e.opposite` has local monodromy in
the cover kernel at `gmEndPoint k e.opposite`, by the definition of `IsTameCoverAt`. A path from
`gmEndPoint k e.opposite` to `gmEndPoint k e`
(`Langlands.CategoryTheory.Galois.fiberFunctorIsoExists`) conjugates it into the cover kernel at
`gmEndPoint k e`, where it acts trivially.

All declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.
