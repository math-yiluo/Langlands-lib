# Cocharacter weight spaces in split coordinates

The module `Langlands.Endoscopy.Weighted.FacetSplitCocharacterWeights` works with a split
chart `S : SplitChart R k` (module `Langlands.Endoscopy.Weighted.FacetSplitChart`) and an
integral linear form `w : D.X →ₗ[ℤ] ℤ` on the character lattice of the based datum. It builds
the cocharacter `ν_w` of the pinned split torus with `⟨χ, ν_w⟩ = w(χ)` for every character
`χ`, and computes the weight spaces of `ν_w` on the geometric Lie algebra in the split
coordinates `S.expand`. It then shows that `ν_w` factors through the fixed group `C` of a
finite-order automorphism `θ` of `G_kbar` that acts on the pinned torus through a map
preserving `w`. The conclusion of `SplitChart.exists_fixed_cocharacter` is word for word the
`torus` field of the structure `Facet.GeometricGrading`
(module `Langlands.Endoscopy.Weighted.FacetGeometricGrading`).

This is the standard description of the grading of a split reductive Lie algebra by a
cocharacter `λ` of a split maximal torus `T`: the Cartan subalgebra `Lie(T)` has weight `0`,
and the root line of `α` has weight `⟨α, λ⟩`. This follows from the root space decomposition
of `Lie(G)` under `T` (Springer, *Linear algebraic groups*, 2nd ed., chapters 7 and 8). The fixed
group statement is the remark that a cocharacter fixed by `θ` has image in the fixed
group of `θ`.

Throughout, `kbar = AlgebraicClosure k`, `T = S.p.toSplitPinning.torus` is the pinned split
torus of `G_kbar` with inclusion `incl = S.p.toSplitPinning.inclusion`, and `κ` is
`Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar`, which identifies the Lie algebra of
`G_kbar` over `kbar` with `Lie(G)(kbar)`. A coordinate vector is `z = (X, c)` in
`Residues R k`, with toral part `X : ToralPoint D kbar` and root coordinates `c : R → kbar`,
and `S.expand z = expand (X, 0) + ∑ a, c a • κ (S.raw a)` (fields `toral` and `roots`).
Weights of `Gm` are the power maps `Gm.powerHom n`, `n : ℤ`.

## The cocharacter of a linear form

- `SplitChart.cocharacter w`: the cocharacter of `T` whose pairing with the character
  `S.L.weight χ` is `w χ`. The pairing `latticePairing T` between characters and cocharacters
  of the split torus `T` is perfect (`IsSplitTorus.isPerfPair_latticePairing`), and
  `S.L.weight : D.X ≃ₗ[ℤ] characterLattice T` identifies characters with `D.X`. So the linear
  form `w ∘ S.L.weight⁻¹` on characters is the pairing with a unique cocharacter.
- `SplitChart.latticePairing_cocharacter`: `⟨S.L.weight χ, cocharacter w⟩ = w χ`.
- `SplitChart.cocharacter_comp`: let `φ : T ⟶ T` be an endomorphism and `ϑ : D.X → D.X` a
  map with `φ ≫ S.L.weight χ = S.L.weight (ϑ χ)` and `w (ϑ χ) = w χ` for every `χ`. Then
  `cocharacter w ≫ φ = cocharacter w`. The pairing is perfect, so it suffices to compare the
  pairings with every character. The pairing `⟨χ', ν⟩` is the exponent of the endomorphism
  `ν ≫ χ'` of `Gm` (`gmEndEquiv`). So `⟨S.L.weight χ, ν_w ≫ φ⟩ = ⟨S.L.weight (ϑ χ), ν_w⟩ =
  w (ϑ χ) = w χ`.
- `SplitChart.cocharacterHom w`: the homomorphism `groupHom (cocharacter w) ≫ incl` from
  `Gm` into `G_kbar`.

## Weight spaces in split coordinates

- `SplitChart.toral_mem_weightSpace`: the toral vectors `κ⁻¹ (S.expand (X, 0))` have
  `cocharacterHom w`-weight `0`. They are toral tangent vectors of the pinning (field
  `toral`). These lie in the `0`-weight space of the whole torus
  (`principalGrade_zero_eq_weightSpace`, module `Langlands.Ngo.PrincipalHeightProof`). The
  weight space of a cocharacter `ν` is the sum of the weight spaces of the torus over the
  characters `χ` with `⟨χ, ν⟩ = n` (`weightSpace_cocharacter_eq_iSup`, module
  `Langlands.GroupScheme.Rational.CocharacterWeightSums`). The character `0` pairs to `0`.
- `SplitChart.raw_mem_weightSpace`: the root vector `S.raw a` has weight `w (root a)`. It
  lies in the torus weight space of `S.L.weight (root a)` (field `mem`), and this character
  pairs with `ν_w` to `w (root a)`.
- `SplitChart.symm_expand_eq`: `κ⁻¹ (S.expand z) = κ⁻¹ (S.expand (X, 0)) + ∑ a, c a • S.raw a`.
- `SplitChart.weightPart w n z`: the coordinates of weight `n`. They are `(X, c')` if
  `n = 0` and `(0, c')` otherwise, where `c' a = c a` when `w (root a) = n` and `0`
  otherwise. `SplitChart.weightPart_mem` shows that `κ⁻¹ (S.expand (weightPart w n z))` has
  weight `n`, from the two previous lemmas.
- `SplitChart.projection_expand`: given the internal direct sum decomposition `hV` of the Lie
  algebra into `cocharacterHom w`-weight spaces, the projection to weight `m`
  (`weightComponentProjection`) of `κ⁻¹ (S.expand z)` is `κ⁻¹ (S.expand (weightPart w m z))`.
  Each summand of `symm_expand_eq` lies in a single weight space. The projection keeps it
  when its weight is `m` (`weightComponentProjection_of_mem`) and kills it otherwise
  (`weightComponentProjection_of_mem_ne`). Distinct integers give distinct weights
  (`Gm.powerHom_injective`).
- `SplitChart.mem_weightSpace_cocharacter_iff`: `κ⁻¹ (S.expand z)` has weight `n` exactly
  when `X = 0` in case `n ≠ 0`, and `c a = 0` for every root `a` with `w (root a) ≠ n`. The
  weight spaces of the action of the split torus `Gm` form an internal direct sum
  (`isInternal_weightSpace_of_isSplitTorus` with `isSplitTorus_gm`). If the vector has weight
  `n`, its projection to every weight `m ≠ n` vanishes. By `projection_expand` and the
  injectivity of `κ⁻¹ ∘ S.expand`, this gives `weightPart w m z = 0`. Taking `m = 0` and the
  values `m = w (root a)` gives the coordinate conditions. Conversely, under the conditions
  `weightPart w n z = z`, and `weightPart_mem` applies.

## The fixed cocharacter

- `SplitChart.exists_fixed_cocharacter`: let `θ` be an automorphism of `G_kbar` with
  `θ ^ m = 1`, `ζ` a primitive `m`-th root of unity, and `j : C ⟶ G_kbar` a morphism
  representing the fixed subgroup of the action `FiniteOrderAction.rootsAction` of `μ_m`
  through `θ`. Suppose `θ` acts on the pinned torus through `φ : T ⟶ T`
  (`incl ≫ θ = groupHom φ ≫ incl`), with `φ ≫ S.L.weight χ = S.L.weight (ϑ χ)` and
  `w ∘ ϑ = w`. Then there is a cocharacter `ν : Gm ⟶ C` such that `κ⁻¹ (S.expand z)` has
  `ν ≫ j`-weight `n` exactly when `X = 0` in case `n ≠ 0` and `c a = 0` for the roots with
  `w (root a) ≠ n`.

  By `cocharacter_comp`, `ν_w ≫ φ = ν_w`, so `cocharacterHom w ≫ θ = cocharacterHom w`. The
  fixed subgroup of the `μ_m`-action is the fixed subgroup of the endomorphism `θ`
  (`FiniteOrderAction.rootsAction_fixedSubgroup`). A homomorphism with `f ≫ θ = f` has image
  in it (`range_le_endomorphismFixedSubgroup_iff`). The homomorphism `cocharacterHom w`
  therefore factors through `j` (`SubgroupFunctor.IsRepresentedBy.factorHom`), and `ν` is the
  factor. Since `ν ≫ j = cocharacterHom w` (`IsRepresentedBy.factorHom_comp`), the weight
  statement is `mem_weightSpace_cocharacter_iff`.
