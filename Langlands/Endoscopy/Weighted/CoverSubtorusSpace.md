# The image of the split centre of the cover, from the derived cocharacters

Waldspurger, §4.4, p. 147. The module `Langlands.Endoscopy.Weighted.CoverSubtorusSpace` proves
`coverSubtorusSpace_of_coverDerivedCocharacter`: `CoverDerivedCocharacterStatement` implies
`CoverSubtorusSpaceStatement`.

## The statements

Let `A` be an actual arrangement (`CentralizerArrangement`) with the root realization
`Rr : RootRealization i₀ R` of the split torus `i₀ : A₀ → D`, the torus `A_R` (`A.V.torus`,
mapped to `A₀` by `f_R = A.V.f`), a face `Q` with its Levi subgroup `L_Q` (`FaceLevi`), the
preimages `L_sc ⊇ R_sc` in the simply connected cover `D_sc → D_der → D` of the derived group
(`CoverLevi`), and a Euclidean realization of the cover with `τ : A_{R_sc} → A_R`
(`CoverArrangement`).

* `CoverSubtorusSpaceStatement` (module `CoverRoots`): every vector of `𝔞_R`
  (`Rr.subtorusSpace f_R`) orthogonal to the central space `𝔞_D = centralSpace R` lies in the
  span `τ_*(𝔞_{R_sc})` of the vectors of the cocharacters `νs ∘ τ ∘ f_R` of `A_{R_sc}`
  (`Rr.subtorusSpace (τ ≫ f_R)`).
* `CoverDerivedCocharacterStatement` (module `CoverDerivedCocharacter`): if a cocharacter `ν`
  of `A_R`, composed with `A_R → A₀ → D`, factors through `D_der → D`, then `n ν = νs ∘ τ` for
  some `n > 0` and some cocharacter `νs` of `A_{R_sc}`.

The module contains no hypothesis beyond the second statement: the theorem is the implication
between the two propositions.

## Linear algebra of a root realization

Write `vector c = equiv (1 ⊗ c) ∈ E` for a cocharacter `c` of `A₀`; it is the image of `1 ⊗ c`
under the injective real-linear map `realMap : ℝ ⊗ X_*(A₀) → E` (the equivalence onto the
realized space `Rr.space` followed by the inclusion). It is additive (`vectorAddHom`,
`vector_sub`, `vector_nsmul`), lands in the realized space (`vector_mem_space`), and the
vectors span the realized space (`mem_span_range_vector`, by induction on tensors).

**Rational intersections** (`span_tmul_inf_le`). For subgroups `U, K` of an abelian group `Λ`,
the real spans of `1 ⊗ U` and `1 ⊗ K` in `ℝ ⊗ Λ` meet in the real span of `1 ⊗ (U ∩ K)`. An
element of the second span is `(ℝ ⊗ incl_K)(y)`; an element of the first is killed by
`ℝ ⊗ (Λ → Λ/U)`; so `y` is in the kernel of `ℝ ⊗ g` for `g : K → Λ/U`. Since `ℝ` is flat over
`ℤ` (Mathlib's instance for torsion-free modules over a Dedekind domain), that kernel is the
image of `ℝ ⊗ ker g` (`Module.Flat.ker_lTensor_eq`), and `ker g = U ∩ K`. Applying the
injective map `realMap` gives `span_vector_inf_le` for the spans of vectors in `E`.

**Roots and Weyl differences** (`root_mem_span`). Let `K` be a subgroup of `X_*(A₀)` containing
`ν - ν ∘ σ_n` for every rational point `n` of the normalizer of `A₀` (acting on `A₀` by
`σ_n = normalizingAut i₀ n`) and every cocharacter `ν`. If the inner product realizes the
reflections (`RootRealization.RealizesReflections`), every root `α ∈ R` in the realized space
lies in the real span `W` of the vectors of `K`. For `α ≠ 0`, choose `n` acting as the
reflection in `α`; then `vector (ν - ν ∘ σ_n) = (2 ⟪vector ν, α⟫ / ⟪α, α⟫) α`. If
`⟪vector ν, α⟫ = 0` for every `ν`, then `α` is orthogonal to the realized space, which contains
it, so `α = 0`; otherwise some coefficient is nonzero and `α ∈ W`.

**The orthogonal complement of the central space**
(`mem_span_of_mem_orthogonal_centralSpace`). With `K` as above, a vector `y` of the realized
space orthogonal to `centralSpace R` lies in `W`. Write `y = w + w'` with `w ∈ W`, `w' ∈ Wᗮ`
(`Submodule.exists_add_mem_mem_orthogonal`). As `W` lies in the realized space, so does `w'`.
Every root of `R` is orthogonal to `w'`: by `RootRealization.roots` it is either in `pad`, whose
span is the orthogonal complement of the realized space (`padSpan`), or a root in the realized
space, hence in `W` by `root_mem_span`. So `w' ∈ centralSpace R` (`mem_centralSpace_iff`), and
`0 = ⟪y, w'⟫ = ⟪w, w'⟫ + ⟪w', w'⟫ = ⟪w', w'⟫`, so `y = w ∈ W`.

## Cocharacters in the derived group

`derivedCocharacters i` is the subgroup of the cocharacters `ν` of a torus `T` such that
`ν` composed with `i : T → G` takes, at every point, values in the derived subgroup functor
`derivedSubgroup G`: the intersection over all test schemes and points of the Library's
`cocharactersEvaluatingIn`. For such `ν` the range of `ν` composed with `i` lies in
`derivedSubgroup G` (`range_le_derivedSubgroup`).

`sub_cocharacterAut_mem`: for a rational point `n` of the normalizer of `T`, the cocharacter
`ν - ν ∘ σ_n` is in `derivedCocharacters i`. At a point, with `p` the value of `ν` composed with
`i` and `c` the constant point `n`, the value of `ν ∘ σ_n` composed with `i` is `c p c⁻¹`
(`groupHom_cocharacterAut_comp`, `comp_innerIso_hom`), so the value of the difference is
`p (c p c⁻¹)⁻¹ = p c p⁻¹ c⁻¹`, a commutator, which lies in `derivedSubgroup G`
(`derivedSubgroup_containsCommutators`).

## The main theorem

Let `x ∈ 𝔞_R` be orthogonal to `centralSpace R`. Let `U` be the subgroup of cocharacters of `A₀`
of the form `ν ∘ f_R` (the range of composition with `f_R`), so that `𝔞_R` is the real span of
the vectors of `U`, and `K = derivedCocharacters i₀`.

1. `x` lies in the realized space, so by `mem_span_of_mem_orthogonal_centralSpace` (with
   `A.reflections` and `sub_cocharacterAut_mem`) it lies in the real span of the vectors of `K`.
2. By `span_vector_inf_le`, `x` lies in the real span of the vectors of `U ∩ K`.
3. For `ν ∘ f_R ∈ U ∩ K`, the homomorphism `ν ∘ f_R` composed with `i₀` has range in the derived
   subgroup of `D`, so it factors through `d : D_der → D`, which represents the derived subgroup
   (`IsDerivedSubgroup.isRepresentedBy`, `SubgroupFunctor.IsRepresentedBy.factorHom`), as
   `κ ≫ d`. `CoverDerivedCocharacterStatement` gives `n > 0` and `νs` with `νs ∘ τ = n ν`, so
   `n · vector (ν ∘ f_R) = vector (νs ∘ τ ∘ f_R) ∈ τ_*(𝔞_{R_sc})`, and dividing by `n` puts
   `vector (ν ∘ f_R)` in `τ_*(𝔞_{R_sc})`.

Hence the span of step 2 lies in `τ_*(𝔞_{R_sc})`, and so does `x`.
