# `Langlands.Endoscopy.Rigid.TorusKernelDivision`

For a valid object `X = [Z → S]` of Kaletha's category `𝒯` with quotient map `q : S → S̄`
(`TorusObject` and `TorusObject.IsValid` of `Langlands.Endoscopy.Rigid.TateNakayama`) and an
integer `N > 0`, the kernel `Z' = ker(q ≫ [N])` of the composite of `q` with multiplication by
`N` on `S̄` gives a valid object `[Z' → S]` with quotient map `q ≫ [N]`, and `Z ⊆ Z'`, so that
`(Z → Z', 𝟙_S, [N])` is a morphism of `𝒯` (T. Kaletha, *Rigid inner forms of real and p-adic
groups*, Ann. of Math. 184 (2016), §4.1, where morphisms of `𝒯` are defined, and §4.2, where
the isogeny `S → S/Z'` is used). Throughout, `K` is an algebraically closed extension of a field
`F` of characteristic `0`; points are `K`-points.

## Contents

General lemmas:

- `hom_ext_of_affinePoints`: two morphisms from an affine group scheme of finite type over `F`
  to a separated `F`-scheme agree if they agree on `K`-points. The group scheme is reduced
  (`AffineCartierSmoothProof.isReduced`, Cartier's theorem in characteristic `0`), so
  `SplitExistence.ext_of_extPoints` applies.
- `isFinite_of_isTorus_of_uniformPower`: a closed subgroup `H` of a torus `T` over `F` is
  finite over `F` if some `n > 0` kills all points of `H` (with values in every `F`-scheme).
  After base change to a field `E` splitting `T`, `T_E` is diagonalizable and
  `RelativeMultiplicativeType.IsDiagonalizable.isFinite_closedSubgroup_of_uniformPower`
  (`Langlands.GroupScheme.Torus.BoundedExponentSubgroup`) gives finiteness of `H_E`; finiteness
  descends along the fpqc morphism `Spec E → Spec F` (`fieldExtension_fpqc`,
  `MorphismProperty.of_pullback_snd_of_descendsAlong`).
- `comp_groupHom_comp_nsmul`: on points, `q ≫ [N]` is `x ↦ q(x)^N`.
- `exists_comp_kernelι`: a homomorphism `z : Z → G` with `f ∘ z = 1` factors through the
  kernel `GroupScheme.kernel f` (`Langlands.AbelianScheme.Kernel`); the factorization is built
  on points with `kernelPointsEquiv` and `homOfPoints`.

The object `[ker(q ≫ [N]) → S]`, with `divisionHom X N` the homomorphism `q ≫ [N] : S → S̄`:

- `z_comp_divisionHom`: `(q ≫ [N]) ∘ z = 1`. By `hom_ext_of_affinePoints` on the finite, hence
  affine, group `Z` it suffices to check `K`-points, where `q` kills `Z(K)` (field `ker` of
  `TorusObject.IsValid`).
- `pow_mem_pointSubgroup`: if `(q ≫ [N])(w) = 1` for `w ∈ S(K)`, then `w^N ∈ Z(K)`.
- `kernel_point_pow_eq_one`: every `K`-point of `ker(q ≫ [N])` is killed by
  `N · |Z(K)|` (`Z(K)` is finite: `finite_pointSubgroup` of
  `Langlands.Endoscopy.Rigid.TorusRestrictionUnique`).
- `division_isValid`: `[ker(q ≫ [N]) → S]` with quotient map `q ≫ [N]` satisfies
  `TorusObject.IsValid`:
  - `S` and `S̄` are the tori of `X`; the inclusion of the kernel is a monomorphism
    (`kernelι_mono`) and a closed immersion (`kernelι_isClosedImmersion`; `S̄` is affine by
    `SplittingAssembly.isAffine_of_isTorus`, hence separated).
  - finiteness: the kernel is affine of finite type (a closed subscheme of the smooth affine
    torus `S`), so by `hom_ext_of_affinePoints` and `kernel_point_pow_eq_one` the power
    `(𝟙)^{N·|Z(K)|}` of its identity morphism is trivial; hence `N · |Z(K)|` kills all its
    points, and `isFinite_of_isTorus_of_uniformPower` applies.
  - surjectivity on `K`-points: multiplication by `N` on the torus `S̄` is flat and surjective
    (`IsTorus.flat_and_surjective_multiplication`) and of finite type, so every `s ∈ S̄(K)` is
    `t^N` for some `t ∈ S̄(K)` (`exists_point_lift_of_locallyOfFiniteType_surjective`, `K`
    algebraically closed); and `t = q(w)` by surjectivity of `q` on `K`-points.
  - kernel on `K`-points: the `K`-points of `S` killed by `q ≫ [N]` are exactly the images of
    the `K`-points of the kernel (`kernelPointsEquiv`).
- `exists_division`: there are `Z'`, `z' : Z' → S` and `g : Z → Z'` with
  `[Z' → S]` (quotient map `q ≫ [N]`) valid and `z ≫ 𝟙_S = g ≫ z'`; take
  `Z' = ker(q ≫ [N])` and `g` from `exists_comp_kernelι` and `z_comp_divisionHom`.
