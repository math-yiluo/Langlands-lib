# Local sections of the normalization map

The module `Langlands/AbelianScheme/NodalPicardLocalSections.lean` proves
that the normalization map `normalizationMap : P ⟶ ∏ⱼ J j` of a
`NodalPicardData` (from `Langlands/AbelianScheme/NodalPicardNormalizationMap.lean`)
has a section over an open neighbourhood of every point of the product of the
Jacobians, assuming `NodalPicardLocalLiftStatement`. Together with the smooth
kernel of `NodalPicardTorusKernel` this gives the smoothness and surjectivity
of the normalization map, the exactness on the right of the normalization
sequence `Pic⁰_{X/k} → ∏ᵢ Pic⁰_{X̃ᵢ/k} → 0` of Bosch, Lütkebohmert and
Raynaud, *Néron Models* (1990), registered as
`bosch-lutkebohmert-raynaud-1990-neron-models`, §9.2, Example 8 (printed
pp. 246–247, PDF pp. 253–254). BLR derive it from the vanishing of `R¹f_*`
of the sheaf `π_* 𝒪_X̃^* / 𝒪_X^*`, which is concentrated at the double
points; the module instead lifts the universal point locally with
`NodalPicardLocalLiftStatement` and uses the connectedness of the product of
the Jacobians to place the lifts in the identity component `P`. All
declarations are in the namespace `Langlands.AbelianScheme.NodalPicardData`.

## Declarations

- `IsLift g L`: for a point `g : T ⟶ ∏ⱼ J j` and a line bundle `L` on
  `X ×_k T`, for every component `Cⱼ` the pullback of `L` to `Cⱼ ×_k T` has
  fibrewise degree zero and its class in `J j` is the `j`-th component of `g`.
- `IsLift.map`: lifts are stable under base change.
- `IsLift.comp_normalizationMap`: if `L` lifts `g` and the class of `L` is
  `y ≫ incl` for a point `y` of `P`, then the normalization map sends `y` to
  `g`.
- `IsLift.exists_factor`: if `L₁` and `L₂` lift the same point and the class
  of `L₂` factors through `P`, so does the class of `L₁`.
- `factors_iff_mem_range`: over a scheme with one point, a point of `Q`
  factors through `P` exactly when its value lies in the image of `P`.
- `IsLift.mem_range_incl_iff`: let `L₁` lift a point `g₁` whose underlying
  morphism is an open immersion and `L₂` lift a point `g₂`, and let `t₁`, `t₂`
  have the same image in `∏ⱼ J j`; then the class of `L₁` at `t₁` lies in the
  image of `P` exactly when the class of `L₂` at `t₂` does.
- `isLift_one`: the trivial line bundle lifts the identity point.
- `universalJacobianBundle j`, `degreeZeroClass_universalJacobianBundle`: a
  line bundle of fibrewise degree zero on `Cⱼ ×_k ∏ᵢ Jᵢ` whose class is the
  projection `jacobianπ j`.
- `exists_isLift_opens`: under `NodalPicardLocalLiftStatement`, every point
  `a` of `∏ⱼ J j` has an open neighbourhood `U` with a line bundle `M` on
  `X ×_k U` lifting the inclusion of `U`.
- `exists_section_of_isLift`: if `M` lifts the inclusion of an open `U` and
  the class of `M` at a point `t` of `U` lies in the image of `P`, the
  normalization map has a section over an open neighbourhood of `t`: an open
  immersion `f : V ⟶ ∏ⱼ J j` with `t` in its image and `s : V ⟶ P` with
  `s ≫ normalizationMap = f`.
- `mem_range_incl_iff_of_isLift_opens`, `mem_range_incl_of_isLift_one`,
  `mem_range_incl_of_isLift_opens`: for a family of such lifts `M b` over
  neighbourhoods `U b` of all points `b`, the class of `M b` at `b` lies in
  the image of `P` for every `b`.
- `exists_local_section`: under `NodalPicardLocalLiftStatement`, every point
  of `∏ⱼ J j` lies in the image of an open immersion `f : V ⟶ ∏ⱼ J j` with a
  morphism `s : V ⟶ P` satisfying `s ≫ normalizationMap = f`.

## Proofs

`IsLift.map` uses `pic_map_baseChange_baseChangeMap` and
`degreeZeroClass_map`. `IsLift.comp_normalizationMap` compares the components
of `y ≫ normalizationMap`, computed by `exists_degreeZeroClass_eq`, with those
of `g`. For `IsLift.exists_factor`, the pullbacks of `L₁ * L₂⁻¹` to all
`Cⱼ ×_k T` have trivial class, hence come from `T`
(`degreeZeroClass_eq_iff`, `range_pic_mapHom_snd_eq_ker_toPicardFunctorHom`);
the field `exists_eq` writes `L₁ * L₂⁻¹ = torusBundle z * pr_T^* M`, so the
class of `L₁` is `(z ≫ torusMap) * y₂` followed by `incl`.

`factors_iff_mem_range` rewrites with
`factors_iff_range_subset_connectedComponent` and
`range_eq_connectedComponent`. For `IsLift.mem_range_incl_iff`, base change
both lifts to `R = Spec κ(t₂)`: the point `R ⟶ T₂ ⟶ ∏ⱼ J j` factors through
the open immersion `g₁` (the Library's `FiniteEtaleImage.liftOver`, since its
image is the image of `t₂`, which is the image of `t₁`), so both base changes
lift the same point of `∏ⱼ J j` over `R`, and `IsLift.exists_factor` together
with `factors_iff_mem_range` on the one-point scheme `R` gives the
equivalence.

`universalJacobianBundle j` exists by `exists_degreeZeroClass_eq` of
`PicardClassMap` (using the rational point `σC j` and `hc j`).
`exists_isLift_opens` applies `NodalPicardLocalLiftStatement` to the family of
the `universalJacobianBundle j` and checks the lift property with
`degreeZeroClass_map`.

For `exists_section_of_isLift`, let `O` be the preimage in `U` of the open
image of `P` under the class of `M`. Over `O` the class of `M` factors through
`P`, say by `y : O ⟶ P` (`factors_iff_range_subset_connectedComponent`), and
the base change of `M` to `O` lifts the inclusion of `O`, so
`IsLift.comp_normalizationMap` gives `y ≫ normalizationMap = O ⟶ ∏ⱼ J j`.

For `mem_range_incl_of_isLift_opens`, let `G` be the set of points `b` at
which the class of `M b` lies in the image of `P`. The image of `P` is open
(the inclusion of the identity component is an open immersion) and closed (it
is a connected component). By `mem_range_incl_iff_of_isLift_opens` (an
instance of `IsLift.mem_range_incl_iff`), for `c ∈ U b`, `c ∈ G` exactly when
the class of `M b` at `c` lies in the image of `P`; hence `G` and its
complement are unions of images under `U b ⟶ ∏ⱼ J j` of preimages of the
image of `P` or of its complement, so `G` is clopen. It contains the identity
point by `mem_range_incl_of_isLift_one` (compare with `isLift_one`, whose
class is `1`). The product of the Jacobians is connected (its structure
morphism has geometrically connected fibres and `Spec k` has one point), so
`G` is everything. `exists_local_section` combines `exists_isLift_opens`,
`mem_range_incl_of_isLift_opens` and `exists_section_of_isLift`.
