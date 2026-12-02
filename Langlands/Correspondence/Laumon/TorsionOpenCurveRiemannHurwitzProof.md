# The Hurwitz formula on open curves with finite coefficients

`Langlands.Henniart.Laumon.torsionOpenCurveRiemannHurwitz` has type
`TorsionOpenCurveRiemannHurwitzStatement.{u}`.
[Statement](TorsionFinitePushforwardReduction.md)

## Statement

Let `k : Type u` be a finite field, `X Y : Over (Spec k)` proper integral curves smooth of
relative dimension `1` over `k`, and `f : Y ⟶ X` a morphism over `k` with `f.left` finite, étale
over a nonempty open `U ⊆ X` whose preimage `V = f⁻¹(U)` is nonempty, mapping the generic point
to the generic point. Let `n = [K(Y) : K(X)]` and `Λ : Type (u + 1)` a finite field with
`ringChar Λ ≠ ringChar k`. Then

`χ_c(V_k̄, Λ) = n · χ_c(U_k̄, Λ) - Σ_{y ∉ V} deg(y) · (δ_y + 1 - e_y)`,

where `χ_c` is `torsionCompactEulerCharacteristic` of the constant sheaf `Λ`
(`constantTorsionSheaf`) along the structure morphisms of `openOver Y V` and `openOver X U`, the
sum is a `finsum` over the points of `Y.left.finitePoints` outside `V`, `deg(y)` is
`Y.hom.degreeOver y`, `δ_y` is `curveDifferentExponent f.left y` and `e_y` is
`f.left.ramificationIndex y`. The curves need not be geometrically connected.

This identity is the Riemann–Hurwitz step of Raynaud's proof of Lemme 1 (M. Raynaud,
*Caractéristique d'Euler–Poincaré d'un faisceau et cohomologie des variétés abéliennes*,
Séminaire Bourbaki 286, 1965, §4, pp. 133–134), transferred to the open curves `V` and `U`.
Raynaud prints the proper-curve formula as `χ(C') = [K' : K] χ(C) + d(K' : K)` (printed p. 134).
Under his own conventions, `χ = 2 - 2g` (printed p. 129) and `d(K' : K)` the degree of the
discriminant (§1, Proposition 1(c), printed p. 131), the degree of the different is subtracted,
not added: for the tame double cover `t ↦ t²` of the projective line in odd characteristic the
different has degree `2`, and the printed formula would give `6` for an Euler characteristic of
`2`. The corrected sign is the one proved in the Library
([`FinitePushforwardRiemannHurwitzProof`](FinitePushforwardRiemannHurwitzProof.md), section
Source), and it is the one used here. Excision along the points outside `V` and `U` supplies the
boundary correction `Σ_{y ∉ V} deg(y) (1 - e_y)` that converts the proper formula into the
open one.

## Contents

The module `Langlands.Correspondence.Laumon.TorsionOpenCurveRiemannHurwitzProof` (namespace
`Langlands.Henniart.Laumon`) contains, besides the main theorem:

- `finsum_negOnePow_mul_of_support_subset`: an integer sequence supported in `{0, 1, 2}` has
  alternating sum `b 0 - b 1 + b 2`.
- `smoothOfRelativeDimension_isProper_geometricFiberToAlgebraicClosure`: the geometric fibre of a
  proper curve smooth of relative dimension one is again one over `k̄`.
- `torsionCompactEulerCharacteristic_constant_of_isProper`: for `Y` proper and smooth of relative
  dimension one over a field `k` (no connectedness assumed) and `Λ` a finite field with
  `ringChar Λ ≠ ringChar k`, the groups `H^i(Y_k̄, Λ)` are finite-dimensional, finitely many are
  nonzero, and `χ(Y_k̄, Λ) = 2 χ(Y, 𝒪_Y)`, where `χ(Y, 𝒪_Y)` is
  `AlgebraicGeometry.Scheme.Modules.eulerChar` over `k`.
- `compactificationOfEq`: a compactification of `g₂` as one of any `g₁ = g₂`, with the same
  factorisation.
- `upperStarConstantTorsionSheafIso`: the pullback of the constant sheaf `Λ` is the constant
  sheaf `Λ`.
- `torsionCompactEulerCharacteristic_constant_openClosed`: for `a : Y ⟶ Spec k` separated,
  quasi-compact and locally of finite type, a quasi-compact open immersion `j : V ⟶ Y`, a
  closed immersion `i : Z ⟶ Y` with complementary images and a finite field `Λ` with
  `ringChar Λ ≠ ringChar k`, `χ_c(Y_k̄, Λ) = χ_c(V_k̄, Λ) + χ_c(Z_k̄, Λ)`.
- `natCard_geometricFiber_specMap`: for a finite separable extension `L/k`, the geometric fibre
  of `Spec L` has `[L : k]` points and dimension zero.
- `torsionCompactEulerCharacteristic_constant_specMap`: `χ_c((Spec L)_k̄, Λ) = [L : k]` for every
  finite field `Λ`.
- `torsionCompactEulerCharacteristic_congr_hom`: for a fixed sheaf `G` on `X` and two equal
  structure morphisms `b₁ = b₂ : X ⟶ Spec k`, each with a compactification, the compact-support
  Euler characteristics of `G` along `b₁` and along `b₂` are equal.
- `torsionCompactEulerCharacteristic_of_isEmpty`: `χ_c` of the empty scheme is `0`.
- `torsionCompactEulerCharacteristic_constant_top`: for `Y` Noetherian, `a` separated and
  locally of finite type and `ringChar Λ ≠ ringChar k`, `χ_c` of the open subscheme `⊤` of `Y` is
  that of `Y`.
- `torsionCompactEulerCharacteristic_constant_removePoint`: over a finite field `k`, with
  `ringChar Λ ≠ ringChar k`, for an open `W` of `Y` and a closed point `y ∈ W` with finite residue
  field, `χ_c(W_k̄, Λ) = χ_c((W ∖ {y})_k̄, Λ) + deg(y)`.
- `torsionCompactEulerCharacteristic_constant_compl_finset`: over a finite field `k`, with
  `ringChar Λ ≠ ringChar k`, for a finite set `S` of points of `Y.finitePoints` and `W = Y ∖ S`,
  `χ_c(W_k̄, Λ) = χ_c(Y_k̄, Λ) - Σ_{y ∈ S} deg(y)`.
- `isClosed_singleton_of_notMem_of_topologicalKrullDim_le_one`: in an irreducible `T₀` space of
  dimension at most one, a point outside a nonempty open subset is closed.
- `torsionCompactEulerCharacteristic_constant_openOver`: for an integral curve `Y` smooth,
  separated and of finite type over a finite field `k`, a nonempty open `V` and
  `ringChar Λ ≠ ringChar k`, `χ_c(V_k̄, Λ) = χ_c(Y_k̄, Λ) - Σ_{y ∉ V} deg(y)`.
- `curveDifferentExponent_eq_zero_of_etale`: for a finite morphism `f : Y ⟶ X` of integral
  curves smooth over a perfect field, generically separable, and étale over an open `U`,
  `δ_y = 0` at every closed point `y` with `f(y) ∈ U`.
- `isSeparable_functionField_of_locallyOfFiniteType_of_etale_morphismRestrict`: a morphism locally of finite type of
  integral schemes that is étale over an open with nonempty preimage and maps the generic point
  to the generic point induces a separable extension of function fields.
- `torsionCompactEulerCharacteristic_constant_riemannHurwitz`: for `f` as in the statement but
  only assumed generically separable, and `ringChar Λ ≠ ringChar k`,
  `χ(Y_k̄, Λ) = n χ(X_k̄, Λ) - Σ_y deg(y) δ_y`, the sum over `Y.left.finitePoints`.

## Proofs

**Proper curves.** On the geometric fibre `Y_k̄`, weil-conjectures'
`AlgebraicGeometry.Scheme.natCard_sheafH_constantZMod_of_smoothOfRelativeDimension_one` gives
`|H^0(Y_k̄, ℤ/ℓ)| = |H^2| = ℓ^c` and `|H^1| = ℓ^{2g}`, with `c` the number of connected components
of `Y_k̄`, `g = dim H^1(Y_k̄, 𝒪)` the arithmetic genus and `ℓ = char Λ`, and `H^q = 0` for
`q > 2`. `torsionCompactCohomologyConstantIso` and `finrank_cohomology_constantTorsionSheaf` of
`Langlands.Correspondence.Laumon.CurveConstantCohomology` turn these into
`dim_Λ H^0 = dim_Λ H^2 = c` and `dim_Λ H^1 = 2g`; negative degrees vanish. Hence
`χ(Y_k̄, Λ) = 2c - 2g = 2 χ(Y_k̄, 𝒪)`, using `h^0(𝒪_{Y_k̄}) = c`
(`AlgebraicGeometry.Scheme.finrankH_unit_zero_eq_natCard_connectedComponents`) and
`χ(𝒪) = h^0 - h^1` on a curve (`AlgebraicGeometry.Scheme.Modules.eulerChar_eq_finrankH_zero_sub_finrankH_one`).
Flat base change (`AlgebraicGeometry.Scheme.Modules.eulerChar_pullback` with
`AlgebraicGeometry.Scheme.Modules.pullbackObjUnitIso`) gives `χ(Y_k̄, 𝒪) = χ(Y, 𝒪_Y)`.

**Excision.** Let `f = a.geometricFiberToAlgebraicClosure`, and let `j'`, `i'` be the base
changes of `j`, `i` to `k̄` (`AlgebraicGeometry.Scheme.Hom.geometricFiberMap`); `i'` is a closed
immersion and the images of `i'` and `j'` are complementary
(`AlgebraicGeometry.Scheme.Hom.range_geometricFiberMap`). With `K` the pullback of `Λ_Y` to `Y_k̄`
in degree `0`, `AlgebraicGeometry.Etale.exists_compactSupport_openClosed_triangle` (Stacks Project,
Tag 0GKP) gives a distinguished triangle whose vertices are `Rf_!K`, `R(j' ≫ f)_!(j'^*K)` and
`R(i' ≫ f)_!(i'^*K)`, for the chosen compactification of `f` and for the chosen
compactifications of the structure morphisms of `V_k̄` and `Z_k̄`, transported along
`j' ≫ f = (j ≫ a).geometricFiberToAlgebraicClosure` and its analogue for `i`
(`compactificationOfEq`). The restrictions `j'^*K` and `i'^*K` are the pullbacks of `Λ_V` and
`Λ_Z` (`upperStarConstantTorsionSheafIso`), and the bounded below `Rf_!` agrees with the unbounded
one (`AlgebraicGeometry.Etale.rightDerivedLowerShriekOfCompactificationPlusCompatibility`).
Applying the triangulated functor `RΓ(Spec k̄, -)`, the homology of the three vertices is
`H^n_c` of `Y`, `V` and `Z`. These are finite-dimensional with finitely many nonzero
(`finiteDimensional_torsionCompactCohomology`, `finite_support_finrank_torsionCompactCohomology`;
constant sheaves are constructible), so `finsum_negOnePow_finrank_homology_obj₂` of
`Langlands.Correspondence.Laumon.TorsionCompactEulerAdditivity` gives the additivity.

**Points.** For `L/k` finite separable, the geometric fibre of `Spec L` is isomorphic to
`Spec(k̄ ⊗_k L)` (`pullbackSymmetry`, `pullbackSpecIso`). The algebra `k̄ ⊗_k L` is étale over the
separably closed field `k̄`, so it is the product of copies of `k̄` indexed by its prime spectrum
(`Algebra.FormallyEtale.equivPiOfIsSepClosed`); comparing dimensions over `k̄`
(`Module.finrank_baseChange`) shows that the prime spectrum has `[L : k]` points, and it is
Artinian, of dimension zero. The geometric fibre is proper over `k̄`, so `H^n_c = H^n`
(`torsionCompactCohomologyConstantIso`). By weil-conjectures' étale cohomology in dimension zero
(`AlgebraicGeometry.subsingleton_sheafH_of_topologicalKrullDim_le_zero` and
`AlgebraicGeometry.nonempty_addEquiv_sheafH_zero_pi_sheafFiber`), together with the fibre of a
constant sheaf (`CategoryTheory.GrothendieckTopology.Point.sheafFiberConstantSheafIso`),
`|H^0(-, ℤ/ℓ)| = ℓ^{[L : k]}` and `H^q = 0` for `q > 0`, so `χ_c = [L : k]`.

**Removing points.** `torsionCompactEulerCharacteristic_constant_top` applies the excision with
`j` the inclusion of `⊤` and `i` its closed complement
(`AlgebraicGeometry.Scheme.Opens.closedComplement`), which is empty, and
`torsionCompactEulerCharacteristic_of_isEmpty` (every sheaf on the empty geometric fibre is zero).
`torsionCompactEulerCharacteristic_constant_removePoint` applies the excision to `W` with `j` the
inclusion of `W ∖ {y}` and `i = W.fromSpecResidueField y`, a closed immersion
(`isClosed_singleton_iff_isClosedImmersion`). The point term is `χ_c` of
`Spec.map (κ(y) ← k)` (`AlgebraicGeometry.Scheme.Hom.specMap_residueFieldAlgebraMap`), which is
`[κ(y) : k]` by the point computation; `κ(y)` is finite, hence finite and separable over the finite
field `k`, and the degree is unchanged along the open immersion `W ⊆ Y`
(`AlgebraicGeometry.Scheme.Hom.degreeOver_comp_of_isIso`).
`torsionCompactEulerCharacteristic_constant_compl_finset` is the induction on `S`; points of
`Y.finitePoints` are closed over a finite field
(`AlgebraicGeometry.Scheme.Hom.finitePoints_eq_closedPoints`).

**Open curves.** `isClosed_singleton_of_notMem_of_topologicalKrullDim_le_one` is the argument of
the first step of the proof of `finite_compl_of_topologicalKrullDim_le_one`
(`Langlands.Correspondence.Laumon.LocalTermsBounds`): if the closure of `x` is not minimal among
irreducible closed sets it is the whole space, and then `x` lies in every nonempty open set. For
a curve `Y` (dimension at most one by `topologicalKrullDim_le_of_smoothOfRelativeDimension`) and
a nonempty open `V`, the complement of `V` is finite (`finite_compl_of_smoothOfRelativeDimension_one`)
and consists of closed points, hence of points of `Y.finitePoints`;
`torsionCompactEulerCharacteristic_constant_openOver` applies the previous step to this finite set
and converts the sum to a `finsum` (`finsum_prop_eq_finset_sum`).

**The different on the étale locus.** At a closed point `y` with `f(y) ∈ U`, the stalk map
`𝒪_{X,f(y)} → 𝒪_{Y,y}` is formally unramified: it is isomorphic as an arrow
(`AlgebraicGeometry.morphismRestrictStalkMap`) to the stalk map of the étale morphism `f ∣_ U`
(`AlgebraicGeometry.FormallyUnramified.stalkMap`). Hence `Ω_{𝒪_{Y,y}/𝒪_{X,f(y)}} = 0`, so the range
of `𝒪_{Y,y} ⊗ Ω_{𝒪_{X,f(y)}/κ} → Ω_{𝒪_{Y,y}/κ}`, which is the kernel of
`Ω_{𝒪_{Y,y}/κ} → Ω_{𝒪_{Y,y}/𝒪_{X,f(y)}}` (`KaehlerDifferential.range_mapBaseChange`), is
everything and the cokernel has length `0`; by `stalkDifferentialsCokernelLength_eq` this length
is `δ_y`.

**Separability.** The composite `f⁻¹(U) ⟶ X` equals `(f ∣_ U) ≫ U.ι`
(`AlgebraicGeometry.morphismRestrict_ι`), so it is formally unramified and locally of finite type;
`isSeparable_functionFieldMap` makes `κ(f⁻¹(U))` separable over `κ(X)`. The map of function fields
of `f⁻¹(U) ⟶ Y` is a `κ(X)`-algebra map `κ(Y) → κ(f⁻¹(U))` (`functionFieldMap_comp`), so
`κ(Y)/κ(X)` is separable (`Algebra.IsSeparable.of_algHom`).

**Riemann–Hurwitz.** With `ℓ = char Λ`, a prime different from `char k`,
`finitePushforwardRiemannHurwitz` gives `χ_c(Y_k̄, ℚ̄_ℓ) = n χ_c(X_k̄, ℚ̄_ℓ) - Σ_y deg(y) δ_y`, and
`compactEulerCharacteristic_unit_eq_two_mul_eulerChar` rewrites both ℓ-adic Euler
characteristics as `2 χ(-, 𝒪)`; the proper-curve step rewrites the finite-coefficient ones in the
same way.

**Main theorem.** Write `A = Σ_{y ∉ V} deg(y) δ_y`, `B = Σ_{y ∉ V} deg(y)`,
`C = Σ_{y ∉ V} e_y deg(y)` and `F = Σ_{z ∉ U} deg(z)`, finite sums over the finite sets of points
outside `V` and `U`. The open-curve step gives `χ_c(V) = χ(Y) - B` and `χ_c(U) = χ(X) - F`.
Since `δ_y = 0` for `y ∈ V`, the Riemann–Hurwitz step reads `χ(Y) = n χ(X) - A`. Regrouping `C` by
the fibres over the points `z ∉ U` (`finsum_notMem_finsum_fibre`,
`finsum_finitePoints_fibre_eq_sum`) and the fundamental identity
`Σ_{y ↦ z} e_y deg(y) = n deg(z)` (`sum_fibreFinset_ramificationIndex_mul_degreeOver`) give
`C = n F`. Then `χ_c(V) = n χ_c(U) - (A + B - C)`, which is the statement since
`Σ_{y ∉ V} deg(y) (δ_y + 1 - e_y) = A + B - C`.

## Imports

`Langlands.MathlibBase`;
[`CurveConstantCohomology`](CurveConstantCohomology.md),
[`TorsionCompactCohomologyFinite`](TorsionCompactCohomologyFinite.md),
[`TorsionCompactEulerAdditivity`](TorsionCompactEulerAdditivity.md),
[`LocalTermsBounds`](LocalTermsBounds.md),
[`QuasiFiniteLowerShriekRanks`](QuasiFiniteLowerShriekRanks.md),
[`CurveDifferentialsStalk`](CurveDifferentialsStalk.md),
[`SplitCoverTrivial`](SplitCoverTrivial.md),
[`TorsionFinitePushforwardReduction`](TorsionFinitePushforwardReduction.md) and
[`FinitePushforwardRiemannHurwitzProof`](FinitePushforwardRiemannHurwitzProof.md) of
`Langlands.Correspondence.Laumon`; and from weil-conjectures
`WeilConjectures.SixFunctors.Etale.Derived.Finiteness.BettiCardinalities`,
`WeilConjectures.AlgebraicGeometry.Curve.RiemannRoch`,
`WeilConjectures.AlgebraicGeometry.Cohomology.EulerChar`,
`WeilConjectures.AlgebraicGeometry.Etale.Compact.EtaleCompactSupportOpenClosedTriangle`,
`WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme`,
`WeilConjectures.SixFunctors.Etale.SupportCohomologyRestriction`,
`WeilConjectures.SixFunctors.Etale.Derived.Finiteness.AbelianConstant`,
`WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor`,
`WeilConjectures.ConstructibleSheaf.Defs`,
`WeilConjectures.WeilSheaf.UpperStarLowerStarAdjunction`,
`WeilConjectures.AlgebraicGeometry.Curve.ZeroDimensional` and
`WeilConjectures.Mathlib.CategoryTheory.Sites.Point.ConstantSheaf`.
