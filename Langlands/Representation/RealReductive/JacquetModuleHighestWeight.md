# Highest weight vectors in subquotients of the Jacquet module

The module `Langlands.Representation.RealReductive.JacquetModuleHighestWeight` derives the
chain conditions on the `𝔤_ℂ`-stable subspaces of the Jacquet module `X^*[𝔫]` from a split
Cartan subalgebra containing the regular element `H₀` and a finiteness hypothesis on central
characters. It is the weight argument of Wallach, *Real Reductive Groups I* (1988),
Lemma 4.1.3 (printed pp. 109–110), applied, as in the proof of Lemma 4.1.4 (printed p. 110),
to the transposed action `λ ↦ λ ∘ π(u)` of `U(𝔤_ℂ)` on `X^*[𝔫]`, which is a right action.

Notation: `X` is a `(𝔤_ℂ, K)`-module with Lie action `π = X.lieAction`, extended to `U(𝔤_ℂ)`
by `UniversalEnvelopingAlgebra.lift`; `P` is a parabolic pair, `𝔫_ℂ = P.complexNilradical`,
`H₀ = P.regularComplex`; `X.JacquetSubmodules P` are the `𝔤_ℂ`-stable subspaces of
`X^*[𝔫] = X.jacquetModule P` (module `JacquetModule`).

## Contents

- `GKModule.comp_lift_mem_of_isLieStableDual`: a subspace `W` of the dual of `X` with
  `l ∘ π(Y) ∈ W` for `l ∈ W`, `Y ∈ 𝔤_ℂ` also has `l ∘ π(a) ∈ W` for every `a ∈ U(𝔤_ℂ)`
  (induction over the tensor algebra, of which `U(𝔤_ℂ)` is a quotient).
- `GKModule.finite_centerCharacters`: if `X` is finitely generated over `U(𝔤_ℂ)`
  (`X.IsFinitelyGenerated`) and every vector is `Z(𝔤_ℂ)`-finite
  (`IsEnvelopingCenterFinite R X.lieAction x` for all `x`), then the algebra characters `χ` of
  `Z(𝔤_ℂ) = R.envelopingCenter` with `χ(z) = 0` whenever `π(z) = 0` are finitely many. For
  generators `x_1, …, x_n`, the map `z ↦ (π(z) x_i)_i` takes values in the finite-dimensional
  space `∏_i span{π(z) x_i}`, and its kernel is the annihilator of `X` because `π(z)` commutes
  with `π(U(𝔤_ℂ))`; `finite_algHom_of_ker` (module `VermaCharacter`) applies.
- `GKModule.exists_eigenvalue_finset_of_splitCartan`: the main statement below.
- `GKModule.wellFounded_jacquetSubmodules_of_splitCartan`: under the same hypotheses,
  `X.JacquetSubmodules P` satisfies `WellFoundedLT` and `WellFoundedGT`, by the chain criterion
  `wellFounded_jacquetSubmodules_of_eigenvalues` of the module `JacquetModuleChainCondition`.

## The main statement

Hypotheses of `exists_eigenvalue_finset_of_splitCartan`:

- `𝔤_ℂ` is finite dimensional and `X / 𝔫 X` is finite dimensional;
- `X` is finitely generated and its vectors are `Z(𝔤_ℂ)`-finite;
- `𝔥 = H` is a split Cartan subalgebra of `𝔤_ℂ` (`IsSplitCartan H`) with an element `H₀ ∈ 𝔥`
  whose image in `𝔤_ℂ` is `P.regularComplex`, and `Y ∈ 𝔥` is real-regular
  (`IsRealRegular H Y`);
- every `h ∈ 𝔥` and every `E` in the positive root submodule `positiveRootSubmodule H Y`
  normalize `𝔫_ℂ` (`⁅E, y⁆ ∈ 𝔫_ℂ` for `y ∈ 𝔫_ℂ`);
- for every algebra character `χ` of `Z(𝔤_ℂ)`, the set of `λ ∈ 𝔥^*` with
  `z - χ(z) ∈ R_Y(λ) = vermaIdeal H Y lam` for all central `z` is finite.

Conclusion: there is a finite set `S ⊆ ℂ` such that for all `V' < V''` in
`X.JacquetSubmodules P` there are `q ∈ V''`, `q ∉ V'` and `c ∈ S` with
`q ∘ π(H₀) - c q ∈ V'`.

Proof. Let `C` be the finite set of characters of `finite_centerCharacters` and `S` the set of
values `λ(H₀)` for `λ` in the union over `χ ∈ C` of the finite sets of the last hypothesis.
Given `V' < V''`, take `l ∈ V'' \ V'`; it vanishes on some `𝔫^k X`. Put
`A = V'' ∩ (𝔫^k X)^⊥`, finite dimensional by `finiteDimensional_dualAnnihilator_nilradicalPower`,
and `B = V'`. With `σ(E) m = m ∘ π(E)` and `ρ(h) = σ(h)` for `h ∈ 𝔥`:

- the `ρ(h)` commute because `𝔥` is abelian;
- for `E` in the weight space of `χ`, `σ(E) ρ(h) - ρ(h) σ(E) = m ↦ m ∘ π([h, E]) = χ(h) σ(E)`;
- `A` and `B` are stable under `ρ(𝔥)` and `σ` of the positive root submodule: `V''` and `V'`
  are `𝔤_ℂ`-stable, and `(𝔫^k X)^⊥` is stable under `σ(E)` for `E` normalizing `𝔫_ℂ`
  (`lieAction_mem_nilradicalPower_of_normalizes`).

`exists_rootKernel_eigenvector` (module `RootKernelEigenvector`) gives `q ∈ A \ V'` and
`λ ∈ 𝔥^*` with `q ∘ π(E) ∈ V'` for positive root vectors `E` and `q ∘ π(h) - λ(h) q ∈ V'`.
The elements `u ∈ U(𝔤_ℂ)` with `q ∘ π(u) ∈ V'` form a right ideal (by
`comp_lift_mem_of_isLieStableDual`) containing the generators of `R_Y(λ)`, hence containing
`R_Y(λ)` (`mul_mem_of_mem_vermaIdeal`). For the character `χ = vermaCharacter hC hY lam`
(module `VermaCharacter`) this gives `q ∘ π(z) - χ(z) q ∈ V'` for central `z`. If `π(z) = 0`
then `χ(z) q ∈ V'`, so `χ(z) = 0` since `q ∉ V'`; thus `χ ∈ C`, `λ` lies in the finite union,
and `c = λ(H₀) ∈ S` satisfies `q ∘ π(H₀) - c q ∈ V'`.

In Wallach's proof the finiteness of the possible weights comes from the Harish-Chandra
isomorphism (3.2.4, printed p. 79): a character of `Z(𝔤)` corresponds to finitely many
`λ ∈ 𝔥^*`, a Weyl group orbit. Here that finiteness is the hypothesis on `R_Y(λ)`.
