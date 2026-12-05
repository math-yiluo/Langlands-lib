# The factor at the distinguished place of a coefficient system of the Harris unitary group

Module `Langlands.Shimura.Unitary.HarrisUnitaryCoefficientFactor`, namespace
`Langlands.Shimura`. It builds on the module `HarrisUnitaryFactorTensorCohomology`, which builds
on `HarrisUnitaryFactorCohomology`.

Let `σ = harrisArchimedeanInvolution n I d`. Its unitary group `σ.unitary` is the real unitary
group of Harris's signature, and `HarrisUnitaryLieAlgebra n I = ∏_{i ∈ I} 𝔤𝔩_n(ℂ)` is the
complexification of its Lie algebra. A coefficient system is a complex vector space `W` with a
representation `ξK` of `σ.unitary` and a Lie algebra representation `ξ` of `∏_{i ∈ I} 𝔤𝔩_n(ℂ)`
such that `ξ` is the differential of `ξK` (`IsHarrisUnitaryDifferential ξK ξ`). Clozel's
coefficient system `HarrisSignatureCharts.IsClozelCoefficient` (module
`UnitaryArchimedeanCoefficient`) asks moreover
that `W` be finite-dimensional and `ξ` irreducible with a prescribed highest weight.

This module splits such a `W` at the distinguished index `d`. It writes `W ≅ M ⊗ S`, where `M`
is an irreducible representation of the factors away from `d` and `S` is a coefficient system
of the factor at `d` alone.

Matrix sizes. The definitions and theorems of this module hold for every `n : ℕ`, as do those
of `HarrisUnitaryFactorCohomology` and `HarrisUnitaryFactorTensorCohomology`. For `n ≥ 1` the
real group is `U(n - 1, 1) × ∏_{i ≠ d} U(n)`, the factor at `d` is `U(n - 1, 1)` and the compact
group of the one-factor pair is `K₁ = harrisUnitaryK n Unit () = U(n - 1) × U(1)`. The factor at
`d` is noncompact for `n ≥ 2`. For `n = 1` it is `U(0, 1) ≅ U(1)`, which is compact. At `n = 0`
the matrix rings on `Fin 0` have one element, so all the groups are trivial and the Lie algebras
are zero (the convention of `HarrisUnitaryArchimedeanPair.md`). The names `U(n - 1, 1)` and
`U(n - 1) × U(1)` below refer to `n ≥ 1`. The factors away from `d` are the groups `U(n)` for
every `n`. Their product `K'` is compact, and it is trivial when `n = 0` or `I = {d}`.

## Sources

- L. Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales
  de GL(n)*, Publ. Math. IHÉS 73 (1991), source `clozel-1991-selfdual-galois`, SHA-256
  `9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`. §3.3 (Lemme 3.8,
  printed p. 116; Lemme 3.9 and Corollaire 3.11, printed p. 118) treats one real place, a
  group `U(p, q)` and its coefficient system. Proposition 4.11(ii), printed p. 129, uses coefficients at all the real
  places.

The splitting is the standard fact that an irreducible finite-dimensional representation of a
product of two groups is a tensor product of irreducible representations of the factors. It is
not taken from Clozel's paper. The module proves it for the Harris unitary group with the
following tools: the Library's Schur-type evaluation lemmas (`intertwinerTensorEvaluation`,
`intertwinerTensorEvaluation_injective` and `intertwiner_eval_injective` in
`IrreducibleTensorEvaluation`), the existence of an irreducible subrepresentation
(`Clifford.exists_isAtom_le` in `Clifford.TensorFactor`), and one-parameter subgroups of the
unitary group (`harrisUnitaryExpCurve`, `isHarrisUnitaryTangent_expCurve` in
`HarrisUnitaryCompactIntertwiner`).

The irreducibility used is that of the Lie algebra representation `ξ`, which is what
`IsClozelCoefficient` provides. The group `σ.unitary` is not shown to act irreducibly. The
group-theoretic part of the argument concerns the compact group `K'` only.

## Covariance of a differential

- `span_harrisUnitaryRealForm_eq_top`: the real form `harrisUnitaryRealForm n I d`
  (`X + σ(X) = 0`) spans `∏ 𝔤𝔩_n(ℂ)` over `ℂ`, through the real and imaginary parts of
  `harrisUnitaryLieRealForm`.
- `harrisUnitaryAd_mem_realForm` and `harrisUnitaryExpCurve_ad`: conjugation by `g ∈ σ.unitary`
  preserves the real form, and `exp(t Ad(g) X) = g exp(t X) g⁻¹`
  (`Matrix.exp_units_conj`).
- `harrisUnitaryDifferential_covariance`: if `ξ` is the differential of `ξK`, then
  `ξK(g) ξ(X) w = ξ(Ad(g) X) ξK(g) w`. Both sides are complex linear in `X`, so it suffices to
  take `X` in the real form. Every linear functional `ℓ` then gives two derivatives at `t = 0`
  of the same function, `t ↦ ℓ(ξK(g) ξK(exp tX) w) = ℓ(ξK(exp(t Ad(g) X)) ξK(g) w)`.
  Uniqueness of derivatives gives equality after every `ℓ`, hence equality.

## The factors away from `d`

- `harrisFactorComplement n d`, written `K'`, is the kernel of `harrisFactorProjection n d`:
  the elements with component `1` at `d`, which form the product of the groups `U(n)` at the
  indices `i ≠ d` (`mem_harrisFactorComplement_iff`).
- `harrisFactorInclusion_commute`: the image of the factor at `d` commutes with `K'`.
- `harrisUnitaryAd_lieInclusion_of_mem_complement`: `K'` fixes the Lie algebra of the factor
  at `d` under the adjoint action.
- `harrisUnitaryExpCurve_mem_complement`: a real-form element with component `0` at `d` has its
  one-parameter subgroup in `K'`.
- `harrisFactorComplementLie_induction`: every element with component `0` at `d` is `Y₁ + i Y₂`
  with `Y₁`, `Y₂` in the real form and with component `0` at `d`. This is the induction
  principle used to pass from one-parameter subgroups of `K'` to its complexified Lie algebra.

## The two parts of an element

- `harrisFactorProjection_inclusion`: the projection to the factor at `d` is a left inverse of
  the inclusion.
- `harrisFactorComplementPart n d : σ.unitary →* K'` is `g ↦ incl(g_d)⁻¹ g`. It is a
  homomorphism because `K'` commutes with the factor at `d`. Moreover
  `g = incl(g_d) · (incl(g_d)⁻¹ g)` (`harrisFactorInclusion_mul_complementPart`).
- `harrisFactorComplementLie n d` is the Lie algebra homomorphism `Y ↦ Y - incl(Y_d)` of
  `∏ 𝔤𝔩_n(ℂ)` to itself. Its image has component `0` at `d`
  (`harrisFactorLieProjection_complementLie`), and it kills the Lie algebra of the factor at `d`
  (`harrisFactorComplementLie_inclusion`).
- `isHarrisUnitaryTangent_inclusion`: the inclusion of a curve of the factor at `d` with tangent
  vector `X` has tangent vector `incl(X)`.
- `harrisUnitaryAd_complementPart` and `harrisUnitaryAd_inclusion` describe the adjoint action
  on the two parts: `Ad(incl(g_d)⁻¹ g)` carries the part of `X` away from `d` to that of
  `Ad(g) X`, and `Ad(incl h)` acts on `incl(X)` as `Ad(h)` acts on `X`.

## Subspaces stable under `K'`

Assume `ξ` is the differential of `ξK`.

- `harrisFactorComplement_lie_mem`: a subspace `U ⊆ W` stable under `K'` is stable under every
  `ξ(Y)` with `Y_d = 0`. For `Y` in the real form, a functional vanishing on `U` and equal to `1`
  at `ξ(Y) u` would have derivative `0` along `t ↦ ξK(exp tY) u ∈ U`. The induction principle
  above gives the general case.
- `harrisFactorComplement_lie_commute`: a linear map commuting with `K'` on a stable subspace
  commutes there with every `ξ(Y)` with `Y_d = 0`, by the same argument.

## The multiplicity space

Let `M` be a subrepresentation of the restriction `harrisFactorComplementRep ξK` of `ξK` to
`K'`.

- `harrisFactorMultiplicity M`, written `S`, is `Hom_{K'}(M, W)`, the space of intertwiners
  from `M` to `W` for `K'`.
- `harrisFactorMultiplicityK M` is the action `h · T = ξK(incl h) ∘ T` of the factor at `d`,
  and `harrisFactorMultiplicityLie M hξ` is the action `X · T = ξ(incl X) ∘ T` of `𝔤𝔩_n(ℂ)`.
  The maps `ξK(incl h)` and `ξ(incl X)` commute with `K'`
  (`harrisFactorInclusionIntertwiner`, and `harrisFactorLieIntertwiner` by covariance), so
  composition with them preserves `S` (`harrisFactorPostcomp`).
- `harrisFactorPartK M` is the action of `σ.unitary` on `M` through
  `g ↦ incl(g_d)⁻¹ g ∈ K'`. `harrisFactorPartLie M hξ` is the action of `∏ 𝔤𝔩_n(ℂ)` on `M`
  by `ξ(Y - incl(Y_d))`, which preserves `M` by `harrisFactorComplement_lie_mem`
  (`harrisFactorPartLie_mem`).
- `harrisFactorMultiplicity_lie_commute`: every `T ∈ S` commutes with `ξ(Y)` for `Y_d = 0`. The
  proof extends `T` linearly to `W` and applies `harrisFactorComplement_lie_commute`.

## The splitting `M ⊗ S ≅ W`

- `harrisFactorEvaluation M : M ⊗ S → W` is `m ⊗ T ↦ T m`, the Library's
  `intertwinerTensorEvaluation` after exchanging the factors.
- `harrisFactorEvaluation_map`: it carries `harrisFactorPartK M g ⊗ (g_d · )` to `ξK(g)`,
  because `ξK(g) = ξK(incl(g_d)) ξK(incl(g_d)⁻¹ g)` and `T` commutes with `K'`.
- `harrisFactorEvaluation_lie`: it carries `π_M(X) ⊗ 1 + 1 ⊗ (X_d · )` to `ξ(X)`, because
  `ξ(X) = ξ(X - incl(X_d)) + ξ(incl(X_d))` and `T` commutes with the first term.
- `harrisFactorEvaluation_lTensor`: `1 ⊗ (X · )` corresponds to `ξ(incl X)`.
- `harrisFactorEvaluation_injective`: if `W` is finite-dimensional and `M` is an atom of the
  lattice of subrepresentations (an irreducible representation of `K'`), the evaluation is
  injective. `M` is then irreducible as a representation
  (`FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom`), and the Library's
  `intertwinerTensorEvaluation_injective` applies.
- `harrisFactorEvaluation_surjective`: if moreover `ξ` is irreducible and is the differential of
  `ξK`, the evaluation is surjective. Its image is stable under every `ξ(X)` by
  `harrisFactorEvaluation_lie`, and it contains `M ≠ 0` (the image of `m ⊗ incl_M`).
- `harrisFactorEvaluationEquiv M hξ hirr hM : M ⊗ S ≃ W` is the resulting linear isomorphism.

## `S` is a coefficient system of the factor at `d`

Let `W` be finite-dimensional, `ξ` the differential of `ξK`, and `M` an atom.

- `harrisFactorMultiplicity_nontrivial`: `S ≠ 0`, since it contains the inclusion of `M`.
- `harrisFactorMultiplicity_finiteDimensional` (an instance): `S` is finite-dimensional. It
  embeds in the linear maps `M → W`.
- `harrisFactorMultiplicity_isIrreducible`: if `ξ` is irreducible, so is the action of
  `𝔤𝔩_n(ℂ)` on `S`. Let `S₁ ⊆ S` be a stable subspace. The image of `M ⊗ S₁` in `W` is stable
  under every `ξ(X)` (`harrisFactorTensorLie_lTensor_mem`), so it is `0` or `W`. If it is `0`,
  then `T m₀ = 0` for all `T ∈ S₁` and a fixed `m₀ ≠ 0` in `M`, so `S₁ = 0`. This uses
  `intertwiner_eval_injective`: an intertwiner from the irreducible `M` vanishing at `m₀` is
  `0`. If it is `W`, then for every `T ∈ S` the element `m₀ ⊗ T` lies in `M ⊗ S₁` by
  injectivity of the evaluation, so `T ∈ S₁` (`mem_of_tmul_mem_range_lTensor`).
- `harrisFactorMultiplicity_highestWeight`: if `ξ` is irreducible with highest weight
  `κ : I → Fin n → ℤ` (`IsHarrisUnitaryHighestWeight`, for the upper triangular Borel
  subalgebra in every factor), then `S` has highest weight `κ_d` (written `fun _ => κ d` on the
  one-point index type). Transport a highest weight vector `w` of `W` to `M ⊗ S` and choose a
  coordinate `φ : M ⊗ S → S` along a basis of `M` with `φ(w) ≠ 0`
  (`exists_tensorCoordinate_ne_zero`). Such a coordinate commutes with every `1 ⊗ f`, and
  `X ∈ 𝔤𝔩_n(ℂ)` acts on `M ⊗ S` as `1 ⊗ (X · )`, corresponding to `ξ(incl X)` on `W`. So `φ(w)`
  is killed by the strictly upper triangular `X`. A diagonal `X` acts on it by
  `∑_i ∑_k κ_i(k) incl(X)_i(k, k) = ∑_k κ_d(k) X(k, k)`.
- `isHarrisUnitaryDifferential_harrisFactorMultiplicity`: the action of `𝔤𝔩_n(ℂ)` on `S` is
  the differential of the action of the factor at `d`. The map `T ↦ T m₀` embeds `S` in `W`
  (`intertwiner_eval_injective`) and has a linear left inverse `F`. A matrix coefficient
  `ℓ(γ(t) · T)` of `S` is the matrix coefficient `(ℓ ∘ F)(ξK(incl γ(t)) T m₀)` of `W`, and
  `incl ∘ γ` has tangent vector `incl X` (`isHarrisUnitaryTangent_inclusion`).

Hence, for `W`, `ξK`, `ξ` as in `IsClozelCoefficient` with highest weight `κ`, the
multiplicity space `S` of any irreducible `M` is a finite-dimensional complex representation
of the factor at `d` (`U(n - 1, 1)` for `n ≥ 1`) whose differential is an irreducible
representation of `𝔤𝔩_n(ℂ)` with highest weight `κ_d`. This is the form of coefficient system
for one group `U(p, q)` in Clozel's Lemme 3.9 and Corollaire 3.11.

## Compatibility with the pairs

- `harrisFactorPart_covariance` and `harrisFactorPart_hcov`: on `M`,
  `ρ_M(g) π_M(X) = π_M(Ad(g) X) ρ_M(g)`. In particular the restriction of `harrisFactorPartK M`
  to `K₀,∞ = harrisUnitaryK n I d` and `harrisFactorPartLie M hξ` satisfy the compatibility of
  modules of `harrisUnitaryPair n I d`.
- `harrisFactorMultiplicity_covariance` and `harrisFactorMultiplicity_hcov`: the same on `S`
  for the factor at `d`, with `K₁ = harrisUnitaryK n Unit ()` and `harrisUnitaryPair n Unit ()`.
- `harrisFactorEvaluationIntertwiner M hξ` is the evaluation as an element of
  `HarishChandraPair.coefficientIntertwiners`. It goes from `M ⊗ S`, with `K₀,∞` acting by
  `harrisFactorTensorK` and `∏ 𝔤𝔩_n(ℂ)` by `harrisFactorTensorLie` (module
  `HarrisUnitaryFactorTensorCohomology`, with `A = M` and `B = S`), to `W` with
  `ξK` restricted to `K₀,∞` and `ξ`.

So `W`, as a module of `harrisUnitaryPair n I d`, has the form `A ⊗ B` treated in
`HarrisUnitaryFactorTensorCohomology`. Here `A = M` is a module of the product pair on which
the factor at `d` acts trivially, and `B = S` is a module of the one-factor pair.

## Existence of `M`

`harrisFactor_exists_isAtom`: a nonzero finite-dimensional `W` contains an atom `M` of the
lattice of subrepresentations of its restriction to `K'` (`Clifford.exists_isAtom_le`).

## General lemmas on tensor products

The module also proves three lemmas on complex tensor products `A ⊗ B`:

- `equivFinsuppOfBasisLeft_lTensor_apply`: in the coordinates `A ⊗ B ≅ (κ →₀ B)` given by a
  basis of `A` (`TensorProduct.equivFinsuppOfBasisLeft`), `1 ⊗ f` acts by `f` on each coordinate.
- `exists_tensorCoordinate_ne_zero`: a nonzero element of `A ⊗ B` has a nonzero coordinate
  `φ : A ⊗ B → B`, and the coordinate maps commute with every `1 ⊗ f`.
- `mem_of_tmul_mem_range_lTensor`: if `a ≠ 0` and `a ⊗ x` lies in the image of `A ⊗ S₁` for a
  subspace `S₁ ⊆ B`, then `x ∈ S₁`.

## Scope

The module does not compute the cohomology of `V ⊗ W` for a module `V` of the product pair. It
does not identify `V ⊗ W` with `(V ⊗ M) ⊗ S` in cohomology, and it does not compute the vectors
of `V ⊗ M` on which the factors away from `d` act trivially. It does not prove that `σ.unitary`
acts irreducibly on `W`, and it does not show that `M` and `S` are unique up to isomorphism.
