# An elliptic Cartan subgroup of a connected `⁰G` is the image of the exponential map

The theorem `Langlands.RealReductive.ellipticCartanSubgroupExp` proves
`EllipticCartanSubgroupExpStatement R` for every `R : RealReductiveGroup 𝔸 G`, with no further
hypothesis: if `⁰G` is connected and `𝔥` is an elliptic Cartan subalgebra (θ-stable of split
rank `0`), every `b` in the Cartan subgroup `B = R.cartanSubgroup 𝔥` of `⁰G` is
`R.cartanZeroExp 𝔥 Y` for some `Y ∈ 𝔥 ∩ ⁰𝔤`. The statement is Knapp's torus theorem for a compact
Cartan subgroup (Knapp 1986, Theorem 4.19 and Corollary 4.23, as cited by the statement's page);
the Lean proof reduces it to the general results of
`Langlands.Geometry.Manifold.LinearLieGroup.CompactMaximalTorus` for the maximal compact
subgroup `K`, realized in `𝔸ˣ` as `R.compactToUnits.range`. The norm on `𝔸` is the Library's
`moduleNormedRing`.

## The maximal compact subgroup

* `isInvariantPositiveForm_compactToUnits_range`: the symmetrized trace form
  `involutionTraceForm R.dagger` is an invariant positive form for `K`. It is symmetric
  (`involutionTraceForm_comm`) and positive definite since `†` is a positive involution
  (`involutionTraceForm_self_pos`). Left and right multiplication by `a` have adjoints left and
  right multiplication by `a†` (`involutionTraceForm_mul_left`, `involutionTraceForm_mul_right`);
  with `u† = u⁻¹` for `u ∈ K` (`mem_compactToUnits_range_iff`) this gives invariance under
  conjugation by `K`, and with `Z† = −Z` for `Z` in the Lie algebra of `K`
  (`compactLieAlgebra_eq_map_realKAlgebra`, `mem_realKAlgebra`) skew-adjointness of the
  commutator with `Z`.
* `isCompact_compactToUnits_range`: `K` is compact (`isCompact_maximalCompact`) and its
  realization in `𝔸ˣ` is continuous.
* `isConnected_compactToUnits_range`: if `⁰G` is connected, so is `K`. With the Cartan
  decomposition `Φ : K × 𝔭 ≃ₜ G`, `Φ (k, X) = k exp X` (`cartanDecomposition`), the map
  `g ↦ (Φ⁻¹ g).1` is continuous from `⁰G` to `K`, and onto because `K ≤ ⁰G`
  (`maximalCompact_le_zeroGroup`) and `Φ⁻¹ k = (k, 0)`.

## The maximal commutative subspace `𝔥 ∩ 𝔨`

`isMaximalCommutative_inf_realKAlgebra`: for an elliptic Cartan subalgebra `𝔥`, the image `𝔱` in
`𝔸` of `𝔥 ∩ 𝔨` is a maximal commutative subspace of the Lie algebra of `K`. Its elements commute
since a θ-stable Cartan subalgebra is abelian (`commute_of_mem_thetaStableCartan`). Let `X ∈ 𝔨`
commute with `𝔱`. Every `Y ∈ 𝔥` is `Y_k + Y_p` with `Y_k = ½ (Y + θY) ∈ 𝔥 ∩ 𝔨` and
`Y_p = ½ (Y − θY) ∈ 𝔥 ∩ 𝔭`, both in `𝔥` since `𝔥` is θ-stable
(`lieCartan_mem_of_isThetaStableCartan`). Split rank `0` gives `𝔥 ∩ 𝔭 = 𝔞_G`
(`inf_pSpace_eq_lieSplitComponent`), whose elements commute with all of `𝔤`
(`commute_of_mem_lieSplitComponent`). So `X` commutes with every element of `𝔥`, and a Cartan
subalgebra contains every element commuting with it, being its own normalizer; hence `X ∈ 𝔥 ∩ 𝔨`.

## Proof of the theorem

Let `b ∈ B`. The polar decomposition of a θ-stable Cartan subgroup
(`exists_cartanSubgroupPolar`) writes `b = t exp X` with `t ∈ B ∩ K` and
`X ∈ 𝔥 ∩ 𝔭 ∩ ⁰𝔤` (`cartanSplitSubspace`). As `Ad (t)` fixes `𝔥`, `t` commutes in `𝔸` with every
element of `𝔥` (`adjoint_eq_self_iff_commute`), in particular with `𝔱`. By
`exists_mem_expUnit_eq_of_commute`, applied to the compact connected group `K` with its invariant
positive form and the maximal commutative subspace `𝔱`, `t = exp Y'` with `Y' ∈ 𝔥 ∩ 𝔨`.

The element `Y = Y' + X` lies in `𝔥`, and in `⁰𝔤`: `Y' ∈ 𝔨 ⊆ ⁰𝔤`
(`realKAlgebra_le_lieZeroGroup`) and `X ∈ ⁰𝔤`, where an element of `R.lieZeroGroup` lies in the
Lie algebra `R.zeroGroupLieAlgebra` of `⁰G` by `range_zeroLieAlgebraInclusion`. Since `Y'` and
`X` lie in the abelian `𝔥`, `exp Y = exp Y' exp X = t exp X = b` in `𝔸ˣ`. Finally
`zeroGroupUnitsEquiv_cartanZeroExp` identifies the image of `R.cartanZeroExp 𝔥 Y` in `𝔸ˣ` with
`exp Y`, and `R.zeroGroupUnitsEquiv` is injective, so `R.cartanZeroExp 𝔥 Y = b`.

The proof uses neither `R.IsConnectedRealPoints` nor `R.IsInnerType`: the split part
`X ∈ 𝔥 ∩ 𝔭 = 𝔞_G` of `b` need not vanish, and it is absorbed into `Y`.
