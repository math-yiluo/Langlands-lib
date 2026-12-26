# Differentials of point identities through a twist

Let `F ⊆ K` be fields with `K` algebraically closed, `G`, `S`, `T` affine group schemes over
`Spec F`, `φ : G_K ≅ S_K` an isomorphism of their base changes along `Spec K → Spec F`, and
`ψ : G(K) ≃* S(K)` the group isomorphism it induces on `K`-points (the compatibility of
`IsBaseChangePointIso`: after identifying `G(K)` with the `K`-points of `G_K` by
`affinePointsBaseChangeMulEquiv`, `ψ x` corresponds to `φ` applied to the point corresponding
to `x`). The module turns an identity of `K`-points `g(t) = c ψ(f(t)) c⁻¹`, for homomorphisms
`f : T ⟶ G`, `g : T ⟶ S` and a fixed `c ∈ S(K)`, into an identity of homomorphisms over `K`
and then into an identity of tangent maps. This is the familiar statement that the
differential of a conjugation is the adjoint action; the content of the module is the
bookkeeping between the point groups of `G` and of `G_K`.

## Declarations

The group isomorphism `TransferFactor.basePoints F K M` in
[SplittingInvariant](../TransferFactor/SplittingInvariant.md) identifies sections of
`M_K → Spec K` with `M(K)`. The lemma `basePoints_eq_sectionsCoeff` expresses its value as the
composite of `AffineWeil.sectionsCoeffEquiv` and `Lie.affineBaseChangeEquiv`.
By `TransferFactor.basePoints_comp_baseChange` in
[ChoiceCentralizerProof](../TransferFactor/ChoiceCentralizerProof.md), composing a section of
`T_K` with the base change of `f : T ⟶ M` corresponds to applying `f` to points.

- `basePoints_sectionOver` identifies the image of `Weighted.GeometricLie.sectionOver K g`
  with `g`.
- `affinePointsBaseChangeMulEquiv_affineBaseChangeEquiv`: `affinePointsBaseChangeMulEquiv`
  is a left inverse of `Lie.affineBaseChangeEquiv` on `K`-points of `M_K`.
- `basePoints_comp_iso` shows that composing a section of `G_K` with `φ` corresponds
  to applying `ψ`.
- `constantPoint_base`: the constant point of a section on the base test `Spec K` is the
  section itself.
- `baseChange_map_eq_comp_innerIso`: if `S` is affine and of finite type over `F`, `T` is of
  finite type over `F` with `T_K` reduced, and `g(t) = c ψ(f(t)) c⁻¹` for all `t ∈ T(K)`,
  then `g_K = f_K ≫ φ ≫ Int(c)`, where `Int(c)` is the inner automorphism of `S_K` given by
  the section `sectionOver K c`.
- `targetMapLinear_eq_adjoint_baseChangeIsoDifferential`: under the same hypotheses, and with
  `G` and `T` also affine, for every `x ∈ Lie(T)(K)`,
  `dg(x) = Ad(c) (baseChangeIsoDifferential F K φ (df(x)))`.

## Proof

For `baseChange_map_eq_comp_innerIso`, two homomorphisms `T_K ⟶ S_K` agree as soon as they
agree on the sections of `T_K` over `Spec K` (`hom_ext_of_basePoints`, which needs `T_K`
reduced and of finite type and `S_K` separated and of finite type; affineness gives
separatedness). A section `p` of `T_K` is sent by `TransferFactor.basePoints` to a point `t ∈ T(K)`.
By `TransferFactor.basePoints_comp_baseChange`, the image of `p` under `g_K` corresponds to `g(t)`. On the other
side, `comp_innerIso_hom` writes the image of `p` under `f_K ≫ φ ≫ Int(c)` as a conjugate of
the image under `f_K ≫ φ` by the constant point of `sectionOver K c`, which is
`sectionOver K c` itself (`constantPoint_base`) and corresponds to `c`
(`basePoints_sectionOver`). The image under `f_K ≫ φ` corresponds to `ψ(f(t))` by
`basePoints_comp_iso` and `TransferFactor.basePoints_comp_baseChange`. The hypothesis then closes the
identity.

For `basePoints_comp_iso`, the section-coefficient comparison commutes with `φ`
(`AffineWeil.sectionsCoeffEquiv_target`), the point corresponding to the section is moved to
`G_K` by `affinePointsBaseChangeMulEquiv_affineBaseChangeEquiv`, the hypothesis on `ψ` is
applied there, and `affineBaseChangeEquiv_affinePointsBaseChangeMulEquiv` returns to `S(K)`.

For the tangent identity, write `x` as the image of an element of `Lie(T_K)(K)` under
`Lie.kernelBaseChangeLinearEquiv`. That comparison carries the tangent map of `g_K` to the
tangent map of `g` (`Lie.kernelBaseChangeLinearEquiv_target`). Substituting
`g_K = f_K ≫ φ ≫ Int(c)`, the tangent map of the composite is the composite of tangent maps
(`Lie.targetMapLinear_comp`), the tangent map of `Int(c)` is the adjoint action of its
constant point (`Lie.targetMapLinear_innerIso`), the comparison intertwines that adjoint
action with `Ad(c)` (`Lie.kernelBaseChangeLinearEquiv_adjoint` and
`Weighted.GeometricLie.affineBaseChangeEquiv_constantPoint_sectionOver`), and what remains
is `baseChangeIsoDifferential F K φ (df(x))` by `baseChangeIsoDifferential_apply`.
