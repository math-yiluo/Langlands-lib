# Injectivity of the restriction to compact components on relative cohomology

The module `Langlands.Shimura.PEL.HarrisTaylorCMMatsushimaInjectivity` proves that restricting
fixed-level automorphic forms of a positive central character `χ` on the Harris CM tower to the
components of a compact atlas induces injective maps on relative Lie algebra cohomology of the
norm-one pair. All vector spaces are over `ℂ`. The module has a generic part, about an arbitrary
Harish-Chandra pair, and a part about the Harris tower.

## A generic criterion

These results live in the namespace `Langlands.Archimedean.HarishChandraPair`.

- `intertwines_aeval_of_intertwines`: if a linear map `f` satisfies `f ∘ S = T ∘ f`, then
  `f ∘ p(S) = p(T) ∘ f` for every polynomial `p`.
- `cohomologyMap_injective_of_central_finiteKernels`. The data are:
  - coefficient intertwiners (`coefficientIntertwiners`, maps commuting with the `K`-actions and
    the Lie actions) `ι : A → M`, `ι' : A → M'` and `j : M' → M`, where `ι'` and `j` are
    injective, `j ∘ ι' = ι`, and the range of `j` contains every `K`-finite vector of `M`;
  - the action of `K` on `A` is covariant for `P.ad`, and every vector of `A` is `K`-finite;
  - a sesquilinear form `B` on `M'` with `B(v, v) = 0 ⇒ v = 0`, invariant under `K`, such that
    for every `X` there are `Y` and `c` with `B(Xv, w) = B(v, Yw) + c B(v, w)`;
  - finitely many Lie elements `Z_j` such that `H' = ∑_j π_{M'}(Z_j)²` is self-adjoint for `B`
    and locally finite (every vector is killed by a monic polynomial in `H'`);
  - an operator `T` on `A` such that every vector is killed by a monic polynomial in `T`, the
    kernel of every monic polynomial in `T` is finite-dimensional, and `T − c H` commutes with
    the Lie action for a scalar `c`, where `H = ∑_j π_A(Z_j)²`;
  - a coefficient intertwiner `g : W₁ → W₂` of finite-dimensional modules with an intertwining
    left inverse `s`.

  The Lie algebra `L` is finite-dimensional. Then `ι ⊗ g` induces an injective map on
  `H^q(𝔤, K; −)` for every `q`.

  Proof. Put `Ω = T − c H`. Since `ι'` is injective and intertwines the Lie actions,
  `ι' ∘ H = H' ∘ ι'`, and every vector of `A` is killed by a monic polynomial in `H`. Since `Ω`
  commutes with the Lie action, it commutes with `H`, and so does `T = Ω + c H`. By
  `exists_monic_aeval_add_smul_eq_zero` (module `RelativeCohomologyCasimirRetraction`), applied
  to `T` and `−c H`, every vector of `A` is killed by a monic polynomial in `Ω`. Applied to `Ω`
  and `c H`, the same lemma puts each joint kernel `ker p(Ω) ∩ ker q(H)` inside a kernel
  `ker r(T)`, which is finite-dimensional. The criterion
  `cohomologyMap_injective_of_finite_retractions` asks, for each finite-dimensional subspace
  `G ⊆ A`, for an intertwiner `r : M' → A` with `r (ι' a) = a` on `G`. Let `W` be the sum of the
  `K`-orbit spans of a basis of `G`. It is finite-dimensional because every vector of `A` is
  `K`-finite, and it contains every `K`-translate of every vector of `G`. One monic polynomial
  `p` kills `W` (`exists_monic_forall_aeval_eq_zero`), so `G` lies in `translateKernel ρA Ω p`.
  Then `exists_retraction_of_finite_casimirKernels` gives `r`, with `H` as the operator on `A`
  and `H'` as the operator on `M'`. `H` preserves every Lie-stable subspace because it is a sum
  of squares of Lie operators.

## Finite vectors

Three private lemmas transfer finiteness of vectors (`FiniteVectors.IsFiniteVector`): along an
injective linear intertwiner (back from the target), along any linear intertwiner (forward),
and to the restriction of the group along a homomorphism.

## The Harris tower

Fix the data of the Harris CM tower (`CentralSimpleUnitaryData` `D`, signature charts `C`), a
positive central character `χ` of the positive real scalars, and a level `U`. `Forms` denotes the
`U`-fixed automorphic forms of character `χ`, with the archimedean stabilizer action `ρ_f` and
the complexified Lie action `π_f` of the actual archimedean pair (`automorphicCharacterLevelKAction`,
`automorphicCharacterLevelLieAction`, with `z = D.positiveRealScalarStabilizer C`). The norm-one
pair is `Q = harrisUnitaryStabilizerPair n I d`, with compact group `K_c` and complexified Lie
algebra `𝔤¹`; it maps to the actual archimedean pair by `D.actualUnitaryPairInclusion C`.

- `cmHarrisLevelUnitaryKAction` and `cmHarrisLevelUnitaryLieAction` are `ρ_f` and `π_f`
  composed with this inclusion: the actions of `K_c` and `𝔤¹` on `Forms`.
- `cmHarrisLevelForm_isFiniteVector`: every form in `Forms` is `K_c`-finite. Every automorphic
  form is finite for the full archimedean stabilizer (`isFiniteVector_automorphicKAction`); this
  passes to the subspace `Forms` and then to `K_c`.
- `cmHarrisLevelUnitary_covariant`: the action of `K_c` on `Forms` is covariant for the
  adjoint action of `Q`. This follows from the covariance of the archimedean actions
  (`automorphicKAction_automorphicLie_apply`) and the compatibility of the inclusion with the
  adjoint actions.

Now fix a compact atlas `S : CMHarrisCompactComponents D C U`, with arithmetic lattices
`Δ_i ⊆ G¹` of its finitely many components (`cmHarrisComponentLatticeFamily`).

- `cmHarrisAutomorphicSmoothRestriction_unitaryCompact` and
  `cmHarrisAutomorphicSmoothRestriction_unitaryLie`: on each component, the Library's restriction
  `cmHarrisAutomorphicSmoothRestriction` takes the action of `K_c` on `Forms` to right
  translation on smooth functions on `Δ_i \ G¹`, and the action of `𝔤¹` to the complexified
  differential.
- `cmHarrisComponentRestrictionIntertwiner` is this restriction, as a coefficient intertwiner
  from `Forms` to the product over `i` of the smooth functions on `Δ_i \ G¹`, with the
  componentwise actions `harrisUnitaryFamilyCompactAction` and `harrisUnitaryFamilyDifferential`.
  `cmHarrisComponentRestrictionIntertwiner_apply` gives its underlying map.
- `cmHarrisAutomorphicSmoothRestriction_mem_finite`: each component of the restriction of a form
  is `K_c`-finite (`harrisUnitaryFiniteSmooth`), since the form is.
- `cmHarrisComponentFiniteRestriction` is the same restriction with values in the product of the
  `K_c`-finite subspaces, and `cmHarrisComponentFiniteRestriction_injective` says it is
  injective (from the Library's `cmHarrisAutomorphicSmoothRestriction_injective`).
- `exists_cmHarrisLevelForms_centralCasimir`: there are finitely many real directions `Y'_j` of
  the norm-one Lie algebra whose images in `𝔤¹` lie in the compact Lie algebra
  `harrisUnitaryCompactLie n I d`, and an operator `T` on `Forms`, such that
  `T − 2 ∑_j π(Y'_j)²` commutes with the action of `𝔤¹`, every form is killed by a monic
  polynomial in `T`, and the kernel of every monic polynomial in `T` is finite-dimensional.
  Proof: the Library's `exists_harrisNormOneAdaptedCasimir` gives real directions `Y_1, …, Y_m`
  spanning the kernel of the multiplier differential, and indices `J` with `Y_j` in the Lie
  algebra of the archimedean stabilizer for `j ∈ J`, such that
  `∑_i Y_i² − 2 ∑_{j ∈ J} Y_j²` is central in the universal enveloping algebra. Take
  `T = ∑_i π_f(Y_i)²` and `Y'_j` the image of `Y_j` under the real chart
  `normOneRealLieChart`, for `j ∈ J`. The image of `Y'_j` in `𝔤¹` corresponds to `1 ⊗ Y_j`
  under the complex chart (`normOneRealLieChart_complexInclusion`), so `Y'_j` acts on `Forms`
  as `Y_j` does, and it lies in the compact Lie algebra by
  `complexLieChartEquiv_map_centralizer`. On the underlying smooth functions
  (`cmHarrisLevelFormToSmooth`, injective), `T − 2 ∑_j π(Y'_j)²` acts as the central element,
  which commutes with every Lie operator. Every form is killed by a monic polynomial in `T`
  because it is `K_∞`-finite and `Z(𝔤)`-finite (`exists_monic_aeval_smoothHarrisSquareSum`),
  and polynomial kernels of `T` are finite-dimensional by the Library's
  `finiteDimensional_cmHarrisAutomorphic_squareSumKernel`, which uses the compact atlas.
- `cmHarrisComponentRestriction_cohomologyMap_injective`: for finite-dimensional coefficient
  modules `W₁`, `W₂` of `Q` and a coefficient intertwiner `g : W₁ → W₂` with an intertwining left
  inverse, the restriction `cmHarrisComponentRestrictionIntertwiner` tensored with `g` induces
  injective maps
  `H^q(𝔤¹, K_c; Forms ⊗ W₁) → H^q(𝔤¹, K_c; (∏_i C^∞(Δ_i \ G¹)) ⊗ W₂)` for every `q`. This is
  `cohomologyMap_injective_of_central_finiteKernels` with `ι'` the restriction to `K_c`-finite
  functions, `j` the inclusion `harrisUnitaryFiniteFamilyInclusion`, `B` the sum of the Haar
  pairings `harrisUnitaryFiniteFamilyPairing`, the directions `Y'_j`, the operator `T` and
  `c = 2`, all from the module `HarrisUnitaryFiniteSmoothFamily` and the lemmas above.

The module declares local instances giving `Submodule.addCommGroup` to the forms of
character `χ`, to `Forms`, and to subspaces of subspaces. Instance search does not find these
additive group structures for nested subspaces, and they are needed for the endomorphism rings
of these spaces.

## Provenance

The statements are derived. For a cocompact discrete subgroup `Γ` and a finite-dimensional
`G`-module `E`, Borel and Wallach, *Continuous cohomology, discrete subgroups, and
representations of reductive groups* (2nd ed., 2000), VII.5.1–5.2 (printed pp. 147–148),
decompose `H^*(Γ; E)` as `⊕_π m(π, Γ) H^*(𝔤, K; H_{π,0} ⊗ E)`, where `H_{π,0}` is the space of
smooth `K`-finite vectors of `π`. The injectivity proved here is an algebraic counterpart of
this decomposition, obtained without splitting off the whole space of forms. For each
finite-dimensional subspace of the forms, one monic polynomial annihilates all its `K_c`-translates.
The image of the corresponding translate kernel admits an invariant orthogonal projection inside
the smooth `K_c`-finite functions on the compact quotients. The resulting retraction fixes the
chosen subspace after restriction, and these retractions give injectivity on relative
cohomology. The module proves no decomposition of cohomology and uses no `L²` theory. It obtains
the retractions from the finite polynomial kernels and the invariant positive pairing through
the criteria of the module `RelativeCohomologyCasimirRetraction`. The central element and the
finite polynomial kernels come from the Library modules `HarrisNormOneCasimir`,
`HarrisCasimirAnnihilation` and `HarrisTaylorCMComponentPolynomialKernels`. The component
restriction follows the component coordinates of Harris and Taylor, *The Geometry and Cohomology
of Some Simple Shimura Varieties*, III.1, pp. 91–92, as in the Library module
`HarrisTaylorCMComponentAutomorphicFunctions`.
