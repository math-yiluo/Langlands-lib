# Directions of the rational parabolics of a chart

The module `Langlands.Endoscopy.Weighted.FacetChartDirection` collects the facts relating
rational cocharacters of a tame chart `C : Chart R P` over a nonarchimedean local field `F`
to its apartment, its rational parabolics and the fixed apartment `t.flat e ∅` of a transport
`t` that the chart realizes. They are the dictionary used to read rational parabolics of the
chart as chambers of the root vectors in the fixed apartment: every rational parabolic with a
restricted chart as Levi is the dynamic parabolic `P(λ)` of a cocharacter `λ` in the apartment,
its Lie algebra consists of the root coordinates of nonnegative pairing with `λ`, the roots of
its Levi are the roots of zero pairing, and the real cocharacter of `λ` is a vector of the
fixed apartment whose inner product with each root vector is the pairing with the root. This is
the standard description of parabolic subgroups by cocharacters, the dynamic method of
Conrad, Gabber and Prasad (*Pseudo-reductive Groups*, Chapter 2), written for the charts of this
Library.

Throughout, `GmF` is the multiplicative group over `F`, `K` is the separable closure of `F`,
and `C.InApartment ψ w` (from `Langlands.Endoscopy.Weighted.FacetGeometricWeights`) says that
on every geometric point the cocharacter `ψ : GmF ⟶ C.G` is conjugate by the chart point to a
point of the pinned torus on which each character `χ` takes the value `u ^ w χ`.

## Results

- `Chart.isMaximalTorus_inclusion`: the pinned torus `C.p.inclusion` of a chart is a maximal
  torus over `F`. The chart pins it as a maximal torus after base change to `K`; it is a closed
  subgroup by descent of closedness along the faithfully flat map `Spec K → Spec F`
  (`IsClosedSubgroup.of_baseChange_of_isAffine`), and then maximal by
  `IsMaximalTorus.of_baseChange`.
- `Chart.exists_factor_of_isCentral`: a central cocharacter `ψ` factors through the pinned
  torus, since a central torus lies in every maximal torus
  (`IsCentral.exists_factor_of_isMaximalTorus`).
- `Chart.inApartment_of_isCentral`: a central cocharacter lies in the apartment. With the
  factorization `τ`, the pairing is `w = ⟨ν, ·⟩ ∘ C.L.weight`, where `ν` is the base change of
  `τ` in the cocharacter lattice of the pinned torus. On a geometric point `u` the point of the
  pinned torus is `u` followed by the base-changed cocharacter; its image in `C.G` is `u ≫ ψ`
  (`Lie.affineBaseChangeEquiv_target`, `IntegralModel.affineBaseChangeEquiv_cocharacter`),
  and it commutes with the chart point by centrality, so conjugation by the chart point does
  not move it. The character values follow from
  `CoordinateWeights.characterValue_cocharacter` and the value of a power map on `Gm`.
- `Chart.exists_neg_root`: the roots of a chart are stable under negation; the reflection of a
  root in itself is its negative (`RootPairing.reflection_apply_self`), read through the chart
  indexing `C.L.index` and the injective weight map `C.L.weight`.
- `Chart.Restricts.inApartment_comp`: if `C.Restricts L h l`, a cocharacter `ψ` in the apartment
  of `L` gives the cocharacter `ψ ≫ l` in the apartment of `C` with the same pairing, using the
  correspondence of torus points `torus_reverse` of the restriction.
- `Chart.not_isOfFinOrder_uniformizer`: the image in `Kˣ` of the uniformizer
  `ClassFieldTheory.Local.localUniformizer F` has infinite order, since its normalized valuation
  is `1`.
- `Chart.InApartment.weight_transport`: if `C.Realizes t` and `C.InApartment ψ w`, then
  `w (t.weight τ χ) = w χ` for every tame operator `τ` and character `χ`. A Galois automorphism
  `σ` realizing `τ` (`WeightImage.exists_realizer`) is applied to the geometric point `u` of
  `GmF` with value the uniformizer `c`. Since `ψ` is defined over `F`, `σ` carries `u ≫ ψ` to
  `σ(u) ≫ ψ` (`GroupScheme.affinePointsTarget_naturality`); the realization `ht.torus` and the
  injectivity of chart points (`WeightImage.point_injective`) identify the torus point of
  `σ(u)` with the transported torus point of `u`. Comparing character values
  (`CoordinateWeights.characterValue_affineMap`) gives `c ^ w χ = c ^ w (t.weight τ χ)` in `Kˣ`,
  and the exponents agree because `c` has infinite order.
- `Chart.Restricts.exists_direction`: for a restricted chart `L` with `C.Restricts L h l` and a
  local parabolic `Q : LocalParabolic Bm l` with Levi `l`, there are a cocharacter `ψ` and a
  pairing `w` with `C.InApartment ψ w`, `Dynamic.parabolic ψ` represented by `Q.p`, and
  `Dynamic.centralizer ψ = SubgroupFunctor.range l`. The parabolic is dynamic
  (`parabolicDynamic`); its Levi then carries a central cocharacter with the same dynamic
  parabolic and with centralizer the Levi
  (`exists_centralCocharacter_of_dynamicParabolic`, `centralizer_eq_of_dynamicParabolic`); that
  cocharacter lies in the apartment of `L` by `inApartment_of_isCentral` and is transferred to
  `C` by `Restricts.inApartment_comp`.
- `Chart.InApartment.mem_range_iff_of_parabolic`: if `C.InApartment ψ w` and the dynamic
  parabolic of `ψ` is represented by `j`, a vector `C.expand (X, z)` in apartment coordinates
  lies in the Lie algebra of `j` exactly when `z a = 0` for each root `a` with
  `w (root a) < 0`. This combines the Lie criterion for represented subgroups
  (`mem_range_of_represented_iff`) with the description of the Lie algebra of a dynamic
  parabolic in the apartment (`InApartment.mem_parabolic_iff`).
- `Chart.Restricts.pairing_eq_zero_iff`: if moreover the centralizer of `ψ` is the restricted
  chart `l`, then `w (root a) = 0` exactly when `a` is a root of `L`. The Lie algebra of the
  centralizer consists of the root coordinates vanishing off the roots of zero pairing
  (`InApartment.mem_centralizer_iff`); testing it on the root vector of `a` and comparing with
  the expansion of the Lie algebra of `L` under the restriction gives both directions.
- `realDirection w`: the real cocharacter `D.XQ →ₗ[ℚ] ℝ` of an integral pairing
  `w : D.X →ₗ[ℤ] ℤ`, namely the rational extension of `w` followed by the inclusion of the
  integers into the reals (`LinearMap.liftBaseChange`). `realDirection_ratMap` evaluates it on a
  character: `realDirection w (ratMap D.X χ) = w χ`. `realDirection_baseChange`: if `w` is
  invariant under an automorphism `f` of the characters, `realDirection w` is invariant under the
  rational extension of `f` (induction on tensors).
- `Chart.InApartment.symm_realDirection_mem_flat`: if `C.Realizes t` and `C.InApartment ψ w`,
  then for every linear equivalence `e : V ≃ₗ[ℝ] RealCocharacters D` the vector
  `e.symm (realDirection w)` lies in `t.flat e ∅`. The condition on the roots of the empty set is
  vacuous, and the transport invariance is `realDirection_baseChange` applied to
  `InApartment.weight_transport`.
- `inner_rootVector_realDirection`: for such a vector, the inner product with the root vector
  `t.rootVector e a` of the fixed apartment is `w (root a)`, by `Transport.inner_rootVector` and
  `realDirection_ratMap`.
