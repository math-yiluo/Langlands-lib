# Field monodromy of a character summand of a cover

Laumon (1987), Remarque (1.1.3.7), printed p. 140, defines Kummer
sheaves through continuous characters of the projective limit of the
groups of roots of unity; these are the Kummer inputs of (2.5.3.1),
printed p. 165. A character of finite order that factors through a
single level of that limit gives a character summand of the cover
obtained by adjoining a root of the uniformizer at that level; these
finite-level summands are the lines treated here. This file computes
the Galois action on the stalk of such a summand for any cover with an
action of a finite additive group.

## Setting

`Q` is an object over a scheme `X`, `A` a finite additive group acting
on `Q` through `d : A → (Q ⟶ Q)` with `d 0 = 𝟙` and
`d (a + b) = d a ≫ d b`, and `χ` an additive character of `A` with
values in the sections ring of the coefficient object `Λ`. The
character summand `L` is the image of the projector
`condensedProjector Λ A Q d χ` on the pushforward of the regular module
along the cover. The hypothesis `hi` used below says that the pullback
of the inclusion of `L` along `Q.hom`, followed by the counit of the
pullback–pushforward adjunction at the regular module, is an
isomorphism.

## Statements

- `characterCoverStalkChart Λ Q A d χ y w hw`: for a point `y : P ⟶ X`
  and a root `w : P ⟶ Q.left` above it, the pullback of the inclusion
  of `L` along `y` followed by projection to the sheet of `w`
  (`condensedRegularSheetProjection`). It is a map from `y^* L` to the
  regular module.
- `isIso_characterCoverStalkChart_of_coverAdjoint`: under `hi` this
  map is an isomorphism.
- `characterCoverPullbackChart`: the same map for a composite point
  `x ≫ h'`, precomposed with the comparison `x^* h'^* ≅ (x ≫ h')^*`.
- `endTensorUnitRingEquiv_traceOrZero_galoisUpperStarEnd_characterCover`:
  let `x : Spec Ω ⟶ X'` be a point of a separably closed field fixed by
  `σ : Spec Ω ⟶ Spec Ω`, let `τ : σ^* ≅ 𝟭` agree at the regular module
  with the comparison of regular modules (`condensedRegularPullbackIso`):
  the inverse component of `τ` followed by the forward comparison is the
  identity. Let `M ≅ h'^* L`. If `σ` moves a
  root `w` over `x ≫ h'` by `d a` and `hi` holds, then the categorical
  trace of the Galois action on `x^* M` (`galoisUpperStarEnd`) is
  `χ (-a)` under `End (𝟙_) ≅ ℚ̄_ℓ` (`CondensedRing.endTensorUnitRingEquiv`).
- `fieldMonodromy_characterCover`: let `V` be a lisse sheaf on
  `Spec K`, `Ω` a separable closure of `K`, `h' : Spec K ⟶ X`, and
  `α` an isomorphism of the condensed module of `V` with `h'^* L` for
  `ℓ`-adic coefficients and a character `χ` with values in
  `PadicAlgCl ℓ`. Let `w` be a root over `fieldGeometricPoint K Ω ≫ h'`
  and assume `hi`. Then the stalk of `V` at the geometric point has
  `Module.finrank` one over `PadicAlgCl ℓ`, and every `σ` in
  `Gal(Ω/K)` that moves `w` by `d a` (that is,
  `(fieldGaloisSpecIso σ).hom ≫ w = w ≫ (d a).left`) acts by the scalar
  `χ (-a)`.

## Proof

`characterCoverStalkChart_eq_evaluation` identifies the chart with
`condensedEvaluation` at the morphism `Over.homMk w hw`, and
`isIso_condensedEvaluation_of_adjoint` gives invertibility from `hi`.
Evaluation is natural in the point: pulling back along `σ` and then
evaluating at `σ ≫ w` agrees with evaluating at `w` and then pulling
back (`characterCoverStalkChart_comp_left`). Evaluating at the
translated root `w ≫ (d a).left` multiplies the chart by `χ a`
(`characterCoverStalkChart_translate`, from the eigenvalue property
`condensedProjector_evaluation_eigen`).

For the Galois action (`characterCoverGalois_comp_chart`), the action
of `σ` followed by evaluation at `w` uses the chart at `w` on the
pulled-back point. Since `σ ≫ w = w ≫ (d a).left` and
`d a ≫ d (-a) = d 0 = 𝟙`, the root `w` is `σ ≫ w` translated by `-a`,
so that chart is `χ (-a)` times the chart at `σ ≫ w`. Naturality
(`characterCoverStalkChart_comp_left`) and the normalization `hτ` of `τ`
at the regular module transport the chart at `σ ≫ w` to the original
chart at `w`. Hence the action of `σ` followed by the chart at `w` is
`χ (-a)` times the chart at `w`. Endpoints that are equal but not
syntactically the same are compared by
`upperStarEqToIso_hom_app_comp_characterCoverStalkChart`.

The trace theorem conjugates the Galois endomorphism of `x^* M` by the
isomorphism `Θ : x^* M ≅ 𝟙_` built from `α` and the pullback chart.
The conjugate is multiplication by `χ (-a)` on the regular module
(`Mod.regularEndRingHom_eq_smul`), so its trace is `χ (-a)`
(`traceOrZero_eq_of_conj_tensorUnit`), read in `ℚ̄_ℓ` through
`endTensorUnitRingEquiv_adicSheafEquivCondensedMod_map_smul`.

For `fieldMonodromy_characterCover`, the Galois element `σ` acts on
`Spec Ω` through `fieldGaloisSpecIso σ`, and `trace_fieldMonodromy`
relates the trace of `fieldMonodromy ℓ K Ω V σ` to the categorical
trace, with `τ` given by `CondensedRing.upperStarIsoIdOfIsSepClosed`
and its normalization `upperStarIsoIdOfIsSepClosed_inv_app_regular`.
Hence the trace of the action of `σ` is `χ (-a)`. The identity element
moves `w` by `d 0`, so the trace of the identity, the rank of the
stalk, is `χ 0 = 1`. In rank one every endomorphism is a scalar
(`LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one`), and the
scalar equals the trace, which is `χ (-a)`.

The general trace theorem takes the invertibility of the cover adjoint
(`hi`) rather than of the chart at the geometric point. The latter
mentions the pullback to `Spec (AlgebraicClosure Ω)`, whose module
category, written with different but equal ring instances, made the
kernel's definitional comparison too slow when the general theorem was
specialized.
