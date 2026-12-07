# Coefficient change of the tensor twist of the strict-chart cones

Module `Langlands.Correspondence.Laumon.VanishingBaseLineCoefficientTwist`,
namespace `Langlands.Henniart.Laumon`. It imports
`Langlands.Correspondence.Laumon.VanishingBaseLineTwist`,
`Langlands.Correspondence.Laumon.SpecializationConeCoefficientTensor`,
`Langlands.Correspondence.Laumon.ChartConeCoefficients`,
`Langlands.CategoryTheory.DerivedConeTensorTwistBifunctor`,
`Langlands.Tactic.FunctorObjUnfold` and
`WeilConjectures.SixFunctors.NearbyCycles.KunnethCoefficientChange`.

## Setting and notation

Let `k` be a field, `f : X ⟶ Spec (endRing k)` a chart over the end trait,
`X^nr` its strict chart (`strictChart (endStrictRingHom k) f`) with projection
`π : X^nr ⟶ X` (`strictChartProjection`), and `i`, `j` the inclusions of the
strict special fibre `S` and of the generic part (the model
`traitNearbyModel (endStrictRingHom k) f`). Let `a : Λ ⟶ Λ'` be a morphism of
commutative coefficient ring objects, and write `T_a` for the derived
extension of scalars along `a` on any scheme
(`L(Mod.extendScalars (coefficientMap a _))`). Let `W₀` be a complex on
`Spec k`, `W₀|_X` its pullback to `X` (`chartBaseLine f Λ W₀`),
`W = Lπ^*(W₀|_X)` its pullback to `X^nr` (`strictBaseLine f Λ W₀`) and
`W'` the pullback of `T_a W₀` (`strictBaseLine f Λ' (baseLineCoefficientChange a W₀)`).
Let `B` be a complex on `X`, `K = Lπ^* B` (`strictChartPullback`) and
`K' = Lπ'^*(T_a B)`, where primes denote the functors for `Λ'`.

The comparisons used are:

* `ψ_Y : T_a(- ⊗ -) ⟶ T_a(-) ⊗ T_a(-)`, the tensor comparison of `T_a` on a
  scheme `Y` (`(derivedExtendScalarsTensorIso a Y).hom`);
* `u_B : T_a(Lπ^* B) ⟶ Lπ'^*(T_a B)` and `v : T_a(Li^* -) ⟶ Li'^*(T_a -)`,
  the components of `derivedUpperStarExtendScalarsIso a π` and
  `derivedUpperStarExtendScalarsIso a i`;
* `c₀ : T_a(W₀|_X) ⟶ (T_a W₀)|_X`, the component at `W₀` of
  `derivedUpperStarExtendScalarsIso a (f ≫ endTraitBase k)`, and
  `c_W = u_{W₀|_X} ≫ Lπ'^*(c₀) : T_a W ⟶ W'` (the map of
  `strictBaseLineCoefficientIso f a W₀`);
* `μ`, `μ'`, the tensorators of `Lπ^*` and `Lπ'^*`
  (`Functor.Monoidal.μIso`);
* `T` and `T'`, the derived cone triangle functors of `genUnit Λ i j` and
  `genUnit Λ' i j`, whose third vertices are the cones of specialization, and
  `ex : T ⋙ T_a.mapTriangle ⟶ T_a ⋙ T'`, the extension of scalars of these
  triangles (`specializationConeExtendScalars a i j`); `(-)₃` is the third
  component of a morphism of triangles;
* `θ`, `θ'`, the tensor comparisons of the cone triangles
  (`chartConeTensorHom Λ f` and `chartConeTensorHom Λ' f`).

The statements (ii)–(iv) assume that `j` is weakly étale (an instance
argument).

## Statements

* (i) `extendScalars_strictBaseLineTensor f a W₀ B`: the decompositions
  `μ⁻¹ : Lπ^*(B ⊗ W₀|_X) ⟶ K ⊗ W` for `Λ` and `Λ'` are intertwined by the
  coefficient comparisons:

  `T_a(μ⁻¹) ≫ ψ_{X^nr}(K, W) ≫ (u_B ⊗ c_W) = u_{B ⊗ W₀|_X} ≫ Lπ'^*(ψ_X(B, W₀|_X) ≫ T_a B ◁ c₀) ≫ μ'⁻¹`.
* (ii) `extendScalars_strictBaseLineTensor_hom₃ f a W₀ B`: the same on the
  third vertices of the cone triangles:

  `T_a(T(μ⁻¹)₃) ≫ ex(K ⊗ W)₃ ≫ T'(ψ_{X^nr}(K, W) ≫ (u_B ⊗ c_W))₃ = (ex(Lπ^*(B ⊗ W₀|_X))₃ ≫ T'(u_{B ⊗ W₀|_X} ≫ Lπ'^*(ψ_X(B, W₀|_X) ≫ T_a B ◁ c₀))₃) ≫ T'(μ'⁻¹)₃`.
* (iii) `extendScalars_chartConeTensorHom_hom₃ f a W₀ B`: the extension of
  scalars of the cones intertwines the tensor comparisons `θ` at `(K, W)` and
  `θ'` at `(K', W')`:

  `ψ_S(T(K)₃, Li^* W) ≫ ((ex(K)₃ ≫ T'(u_B)₃) ⊗ (v_W ≫ Li'^*(c_W))) ≫ θ'(K', W')₃ = T_a(θ(K, W)₃) ≫ ex(K ⊗ W)₃ ≫ T'(ψ_{X^nr}(K, W) ≫ (u_B ⊗ c_W))₃`.
* (iv) `tensorTwist_coefficient_of_eq f a W₀ h hW hW' B ha ha₀`: let
  `h : StrictTraitGenericPointsWeaklyEtaleStatement`, assume `W` and `W'`
  dualizable (`hW`, `hW'`), and let `H = chartSpecializationCone Λ f h` and
  `H' = chartSpecializationCone Λ' f h` be the functorial cones of
  specialization. Let `a₁` and `a₀` be maps from `T_a` of the third vertices
  of `H` at `K` and at `Lπ^*(B ⊗ W₀|_X)` to the third vertices of `H'` at
  `K'` and at `Lπ'^*(T_a B ⊗ (T_a W₀)|_X)`, and suppose that
  - `ha : a₁ = ex(K)₃ ≫ T'(u_B)₃`;
  - `ha₀ : a₀ = ex(Lπ^*(B ⊗ W₀|_X))₃ ≫ T'(u_{B ⊗ W₀|_X} ≫ Lπ'^*(ψ_X(B, W₀|_X) ≫ T_a B ◁ c₀))₃`.

  Write `t_b` for the map `T_a(Φ) ⟶ Φ'` transported from `b` to the chosen
  vanishing cycles (`H.transportHom … H' … T_a b`), and `tw`, `tw'` for the
  twists `tensorTwist` of the strict-chart cones by `W` along `μ⁻¹` and by
  `W'` along `μ'⁻¹` (the maps `Φ(B ⊗ W₀|_X) ⟶ Φ(B) ⊗ Li^* W` of the module
  `VanishingBaseLineTwist`). Then

  `T_a(tw) ≫ ψ_S(Φ(B), Li^* W) ≫ (t_{a₁} ⊗ (v_W ≫ Li'^*(c_W))) = t_{a₀} ≫ tw'`.

In (iv), `v_W ≫ Li'^*(c_W)` is the map of `specialBaseLineCoefficientIso f a W₀`
and `T_a B ◁ c₀` after `ψ_X(B, W₀|_X)` is the map of
`baseLineInputCoefficientIso f a W₀ B` (module `LocalFourierBaseChange`). The
maps `a₁` and `a₀` are the coefficient comparisons of the cones of
specialization (`chartConeCoefficient`, module `ChartConeCoefficients`)
followed by the cone maps of `u_B` and of the comparison for `B ⊗ W₀|_X`.
Statement (iv) is the identity of the clause
`IsVanishingBaseLineTwistCoefficient` of the module `LocalFourierBaseChange`
written for the twists `tensorTwist` of the strict-chart cones and the
transported maps `t_{a₁}`, `t_{a₀}`; this module does not prove that clause.

These compatibilities are internal and are not stated in the literature.
SGA 7 II, Exposé XIII (2.1.2.4), printed p. 100, gives the specialization
triangle whose third vertex is the complex of vanishing cycles; Laumon (1987),
(2.5.2), printed p. 165, states that the local Fourier transforms commute
with the base change along an extension `k₁` of `k`, through the canonical
projections `η ⊗_k k₁ → η` and `η' ⊗_k k₁ → η'`; this is the context in
which the twists by complexes from the base field are used.

## Proof

(i): the monoidal compatibility of `derivedUpperStarExtendScalarsIso a π`
with the tensor comparisons of `Lπ^*`, `Lπ'^*` and `T_a`
(`comparisonCompatible_derivedUpperStarExtendScalarsIso`, in the form
`Adjunction.ComparisonCompatible.tensorHom` at `(B, W₀|_X)`) gives
`T_a(μ⁻¹) ≫ ψ_{X^nr} = u_{B ⊗ W₀|_X} ≫ Lπ'^*(ψ_X) ≫ μ'⁻¹ ≫ (u_B⁻¹ ⊗ u⁻¹)`.
Together with `u⁻¹ ≫ u = 𝟙` at `B` and at `W₀|_X`, `Functor.map_comp` of
`Lπ'^*` and the naturality of `μ'⁻¹` in the second variable
(`Functor.OplaxMonoidal.δ_natural_right`), the claim is
`comp_tensorHom_comp_eq_of_eq` (module `DerivedConeTensorTwistBifunctor`).

(ii): `map_hom₃_comp_app_hom₃_comp_eq` for the natural transformation `ex`
and the morphism `μ⁻¹`, with hypothesis (i).

(iii): `comp_tensorHom_comp_comp_eq` with
- `hM`: `specializationConeExtendScalars_tensor_hom₃` (module
  `SpecializationConeCoefficientTensor`) at `(K, W)`, the compatibility of
  `ex` with the tensor comparisons of the cone triangles;
- `hN`: `tensorComparison_hom₃_naturality` for `θ'` along `u_B` and `c_W`;
- `ht`: `Functor.map_comp` of `T'` and `Pretriangulated.comp_hom₃`.

(iv): after substituting `ha` and `ha₀`, the statement is the conclusion of
`tensorTwist_coefficient_tensorIso` for `L = T_a` on `S`, `ψ = ψ_S` and
`s = v_W ≫ Li'^*(c_W)`, with hypotheses (ii) for `hg`, (iii) for `hd'`, and
the invertibility of the third components of `θ` and `θ'`
(`isIso_tensorComparison_hom₃`, with the identifications of their first two
components from `chartConeTensorHom_hom₁` and `chartConeTensorHom_hom₂_eq`,
which use `hW` and `hW'`).

The lemmas are applied with `hkapply` and `kexact` (module
`Langlands.Tactic.KernelCongr`), whose conversions are checked by the kernel.
Before that, the composite and bifunctor forms of objects in the hypotheses
and goals are evaluated by `dsimp` and, in (iii), the remaining partially
applied bifunctor forms (the functor arguments of the components
`NatTrans.app`) by `unfold_functor_obj` (module
`Langlands.Tactic.FunctorObjUnfold`); in (iii)
`chartConeTensorHom` is unfolded to `unitConeTensorHom`, the form in which
`specializationConeExtendScalars_tensor_hom₃` is stated.
