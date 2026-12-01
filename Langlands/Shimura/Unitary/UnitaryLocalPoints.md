# Local points of the rational unitary group

This module describes the points of the rational unitary group scheme
`G₀ = D.rationalUnitaryGroupScheme` of a central simple CM datum
`D : CentralSimpleUnitaryData E K A n` over the coefficient rings that occur in its local and
archimedean theory. Here `E` is a totally real number field, `K` a totally imaginary quadratic
extension of `E`, and `A` a central simple `K`-algebra with an involution of the second kind
`σ = D.rationalInvolution`, viewed over `ℚ`. For a commutative `ℚ`-algebra `S`,
`G₀(S) = {x ∈ (S ⊗_ℚ A)ˣ : x σ(x) = 1}`. All identifications are group isomorphisms, and the
module proves they are compatible with the inclusion of `G₀` into the similitude group and with
change of coefficients.

## Origin

In Clozel's notation (L. Clozel, *Représentations galoisiennes associées aux représentations
automorphes autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), §3.1, printed p. 106), `(D, *)` is a
division algebra over the CM field with an involution of the second kind, and `U` is the unitary
group over the totally real field that `(D, *)` defines. `G₀` is the restriction of scalars of
`U` to `ℚ`, so `G₀(ℚ_p) = U(E ⊗ ℚ_p)` and `G₀(ℝ) = ∏_{v | ∞} U(E_v)`. These are the local groups
on which Clozel's descent (§4, printed pp. 119–130) takes place. Clozel uses them without a
formal comparison of points. This module supplies that comparison for the Library's scheme
`G₀`, its points at places (`PlaceGroupPoints`), the local similitude points
`KottwitzUnramified.LocalPoints`, and the archimedean charts `HarrisSignatureCharts`. Every
statement is an internal consequence of the published point comparisons:

- `rationalUnitaryPointsEquiv`, `unitaryInclusion_points` (module `UnitaryGroupScheme`);
- `rationalAffinePointsEquiv`, `rationalAffinePointsEquiv_naturality` (module
  `RationalGroupScheme`);
- `Corepresented.affineSectionsAlgEquiv`, `Corepresented.map_affineSectionsIso_pointsEquiv`
  (module `CorepresentedAffineComparison`);
- `HarrisSignatureCharts.realMatrixEquiv`, `realMatrixEquiv_involution`,
  `realSimilitudesEquiv` (module `RealSplitting`);
- `AlgebraInvolution.unitaryEquiv`, `unitaryEquiv_inclusion` (module
  `InvolutionBaseChangeTower`).

## Generic algebra (`AlgebraInvolution`)

For an algebra involution `σ` of an `R`-algebra `A`:

- `unitaryInclusion_injective`: the inclusion `σ.unitary → σ.similitudes`, `x ↦ (x, 1)`, is
  injective.
- `mem_range_unitaryInclusion`: a similitude lies in its image exactly when its multiplier is
  `1`. The proof uses the published `unitaryEquivKernel`.
- `unitaryMap f`, for `f : S →ₐ[R] T`, is the change of coefficients
  `changeCoefficients f : S ⊗_R A → T ⊗_R A` restricted to unitary units. It preserves
  `x σ(x) = 1` because `changeCoefficients f` commutes with the scalar-extended involutions
  (`changeCoefficients_involution`). `unitaryMap_val` computes the underlying unit.
  `unitaryMap_inclusion` shows that, read as similitudes of multiplier one, it is the published
  coefficient map `σ.pointsMap f` of similitude points.
- `unitaryMapEquiv e`, for `e : S ≃ₐ[R] T`, is the resulting isomorphism of unitary groups, with
  inverse `unitaryMap e.symm`. `changeCoefficients_symm_apply` gives the inverse law, by induction
  on tensors.

## Points over a rational algebra

`rationalUnitaryAffinePointsEquiv S : G₀.affinePoints S ≃* (σ.baseChange S).unitary`, for
`S : CommAlgCat ℚ`, composes two maps. The first is the published comparison
`rationalUnitaryPointsEquiv` on the affine test scheme `Spec S`, whose target is the unitary
group over the relative global sections of `Spec S`. The second is `unitaryMapEquiv` along the
identification `Corepresented.affineSectionsAlgEquiv S` of those sections with `S`.

- `rationalUnitaryAffinePointsEquiv_inclusion` states that applying `unitaryInclusion` to the
  image of a point `x` gives `rationalAffinePointsEquiv S (x ≫ rationalUnitaryInclusion)`. The
  latter is the similitude attached by the published comparison to `x` composed with the scheme
  inclusion of `G₀` into the similitude group scheme. The proof chains `unitaryMap_inclusion`,
  `unitaryInclusion_points` and `map_affineSectionsIso_pointsEquiv` for the similitude functor.
- `rationalUnitaryAffinePointsEquiv_naturality` states that for `a : S ⟶ S'` the identification
  carries `affinePointMap a` to `unitaryMap a.hom`. The proof applies the injectivity of
  `unitaryInclusion`, the previous lemma on both sides, and the published
  `rationalAffinePointsEquiv_naturality`.

## Finite places

Let `p : FinitePlace ℚ` and `ℚ_p = p.adicCompletion ℚ`. `PlaceGroupPoints ℚ G₀ (.inr p)` is, by
definition, `G₀.affinePoints` of the completion `FiniteCompletion ℚ p`.

- `unitaryLocalPointsEquiv p : PlaceGroupPoints ℚ G₀ (.inr p) ≃* (σ.baseChange ℚ_p).unitary` is
  `rationalUnitaryAffinePointsEquiv` at that completion.
- `unitaryLocalInclusion p : PlaceGroupPoints ℚ G₀ (.inr p) →* KottwitzUnramified.LocalPoints
  D.toSecondKindInvolution p` is the inclusion `G₀(ℚ_p) → G(ℚ_p)` into the local similitude
  points `σ.Points ℚ_p`: the identification followed by `unitaryInclusion`. A point maps to the
  similitude with the same unit and multiplier one (`unitaryLocalInclusion_unit`).
- `unitaryLocalInclusion_apply` identifies it with composition with the scheme inclusion
  `rationalUnitaryInclusion`, read through `rationalAffinePointsEquiv`. The inclusion defined
  algebraically is therefore the one induced by the morphism of group schemes.
- `unitaryLocalInclusion_injective` states that it is injective.
  `mem_range_unitaryLocalInclusion` states that its image is the set of local similitudes of
  multiplier one, i.e. the kernel of `AlgebraInvolution.Points.multiplier`. Together these
  identify `G₀(ℚ_p)` with the multiplier-one subgroup of `G(ℚ_p)`. Subgroups of `G(ℚ_p)`
  given in the coordinates of `KottwitzChart`, such as hyperspecial levels and Borel
  subgroups, pull back along this inclusion to subgroups of `G₀(ℚ_p)`.
- `unitaryLocalInclusion_evaluation` states compatibility with the adelic points. Take a point
  of `G₀` over the finite adeles and evaluate it at `p` (the coefficient map
  `finiteEvaluation p`); then include it in `G(ℚ_p)`. The result equals including it in the
  finite adelic similitude group and then applying `pointsMap (finiteEvaluation p)`.

## The archimedean place

The completion of `ℚ` at its infinite place is identified with `ℝ` by the published
`AdelicWeilRestriction.realRatCompletion : ℝ ≃ₐ[ℚ] Rat.infinitePlace.Completion`.

- `unitaryRealPointsEquiv : G₀.affinePoints ℝ ≃* (σ.baseChange ℝ).unitary` is
  `rationalUnitaryAffinePointsEquiv` at `ℝ`.
- `unitaryArchimedeanPointsEquiv : PlaceGroupPoints ℚ G₀ (.inl Rat.infinitePlace) ≃*
  (σ.baseChange ℝ).unitary` is the identification at the completion, followed by
  `unitaryMapEquiv realRatCompletion.symm`. `unitaryArchimedeanPointsEquiv_eq` shows that it
  equals `unitaryRealPointsEquiv` after moving the point to `ℝ` along `realRatCompletion.symm`. It
  is an instance of the naturality lemma.
- `unitaryArchimedeanInclusion` is the inclusion into the real similitudes
  `(σ.baseChange ℝ).similitudes`, and `unitaryArchimedeanInclusion_injective` states that it is
  injective.

Fix archimedean charts `C : HarrisSignatureCharts D.toSecondKindInvolution n Φ`. The chart
`D.realMatrixEquiv C : ℝ ⊗_ℚ A ≃ₐ[ℝ] ∏_{τ : E → ℝ} M_n(ℂ)` carries `σ` to
`harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished`. That involution is the product of
the adjoint involutions `signatureAdjoint n r_τ` of the Hermitian forms of signature
`(n - 1, 1)` at the distinguished real place and `(n, 0)` at the others
(`realMatrixEquiv_involution`).

- `unitaryRealChartEquiv C` is the induced isomorphism of unitary groups
  `(σ.baseChange ℝ).unitary ≃* ∏_τ U(r_τ, n - r_τ)`, via `AlgebraInvolution.unitaryEquiv`.
  `unitaryRealChartEquiv_unit` computes the underlying matrices. `unitaryRealChartEquiv_inclusion`
  shows it restricts the published chart `C.realSimilitudesEquiv D.totallyRealBasis` of the real
  similitude group.
- `unitaryArchimedeanChartEquiv C` composes it with `unitaryArchimedeanPointsEquiv`. This
  identifies the archimedean points of `G₀` with `∏_τ U(r_τ, n - r_τ)`, Clozel's
  `G₀(ℝ) = ∏_{v | ∞} U(E_v)`.
- `unitaryArchimedeanFactor C τ` is the factor at the real place `τ`, a homomorphism to
  `GL_n(ℂ)`. `unitaryArchimedeanFactor_val` computes it, and `unitaryArchimedeanFactor_mem`
  shows that the factor `g` satisfies `g · σ_τ(g) = 1` for the signature involution `σ_τ` at
  `τ`, i.e. it lies in the unitary group of the Hermitian form at `τ`.

## Scope

The module identifies the groups of points and their inclusions. It does not put topologies on
the targets, and it does not compare the topology of `PlaceGroupPoints` with any topology on
`(σ.baseChange ℚ_p).unitary`. Statements that need a topology on `G₀(ℚ_p)` use the published
topology of `PlaceGroupPoints`. It makes no assertion about hyperspecial subgroups, smoothness,
or reductivity of `G₀`.
