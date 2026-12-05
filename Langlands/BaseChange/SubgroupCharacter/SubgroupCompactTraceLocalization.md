# Localization of the compact trace tests in a semisimple descent on an open subgroup

The module `Langlands.BaseChange.SubgroupCharacter.SubgroupCompactTraceLocalization` proves the
compact trace localization step of the semisimple descent for an open subgroup `K` of the unit
group of a finite-dimensional semisimple ultrametric normed algebra `A`. The Library proves this
step as `cyclicCompactTraceLocalization` for the semidirect product of `GL_n(E)` with a cyclic
group, a group into which all of `GL_n(E)` embeds openly. That result does not apply to `K`,
because `Aˣ` does not embed into `K`. The intended case is `A = M_n(F)` and `K = det⁻¹(N)` for
an open subgroup `N` of finite index in `Fˣ`.

Notation: `S = adjointFixedAlgebra α` is the subalgebra of the fixed points of an algebra
automorphism `α` of `A`, `U = adjointConjugationDomain α` is the Library's descent domain in
`S`, and `U_K = subgroupConjugationDomain α K` is the part of `U` on which `1 + y` lies in `K`.
`subgroupSliceConjugation α K s : K × U_K → K` is the descent map `(g, y) ↦ g (s (1 + y)) g⁻¹`
of the module `Langlands.BaseChange.SubgroupCharacter.SubgroupSemisimpleDescent`.
`L(X, r)` is the closed ball of radius `r` about `0` in `X`, as an additive subgroup, and
`normUnitCongruence r ≤ Xˣ` is `{k : ‖k - 1‖ ≤ r}`. `subgroupNormUnit`, `subgroupNormSlice` and
`subgroupNormSliceHom` are from `Langlands.BaseChange.SubgroupCharacter.SubgroupCompactDescent`:
the preimage in `K` of a norm congruence level, the chart `m ↦ m - 1` from a norm congruence
level `M` of `S` to `U_K`, and the inclusion of `M` into `K`.

## Auxiliary results

- `compactOpenExhaustion_of_ultrametric X`: a proper normed additive commutative group `X` with
  ultrametric norm has a compact open exhaustion (`CompactOpenExhaustion X`). The closed balls
  `L(X, r)`, `r > 0`, are compact open subgroups; every compact set lies in one and every
  neighbourhood of `0` contains one.
- `unitConjugationAlgEquiv u`: for a commutative semiring `F`, an `F`-algebra `A` and `u ∈ Aˣ`,
  the `F`-algebra automorphism `x ↦ u x u⁻¹` of `A` (`unitConjugationAlgEquiv_apply`).
  `unitConjugationAlgEquiv_symm_units u g` states that its inverse maps a unit `g` to
  `u⁻¹ g u`.
- `unitConjugation_mul_fixedUnit α s hαs m u`: let `F` be a complete nontrivially normed field,
  `A` a finite-dimensional normed `F`-algebra, `α` an `F`-algebra automorphism of `A` and
  `s ∈ Aˣ` with `α x = s x s⁻¹` for all `x ∈ A` (`hαs`). For a unit `m` of `S` and `u ∈ A`,
  conjugation by `s m` maps `u` to `fixedUnitAdjoint α m u = m α(u) m⁻¹`. Indeed `m` and `m⁻¹`
  are fixed by `α`, so they commute with `s`.
- A private lemma, the Library's lemma of the same content in `CyclicCompactTraceLocalization`:
  conjugation by `normUnitCongruence q` with `max 1 ‖1‖ · q < 1` preserves the annihilator of
  `L(A, r)` under a self-dual bicharacter invariant under conjugation by `Aˣ`.

## The statement

`SubgroupCompactTraceLocalizationStatement α K s ν ρ π hπ ψ P T` has as parameters a proper
nontrivially normed field `F` with ultrametric norm and characteristic zero; a normed `F`-algebra
`A` with ultrametric norm, complete, finite-dimensional, second countable, with a compact open
exhaustion and Borel σ-algebras on `A` and `Aˣ`; an `F`-algebra automorphism `α` of `A`; a
subgroup `K` of `Aˣ` that is locally compact and totally disconnected, with `s ∈ K`; Borel
σ-algebras on `S` and `Sˣ`; a right-invariant Haar measure `ν` on `K`; an additive Haar measure
`ρ` on `S`; an admissible representation `π` of `K` on a complex vector space `W` (witness
`hπ`), with character distribution `D = Character.distribution ν π hπ`; a unitary additive
character `ψ` of `F`; a linear map `P` from tests on `K × U_K` to tests on `K`; and a
distribution `T` on `U_K`.

Put `eA = pairingCharacter ψ (regularTraceForm F A)`, the bicharacter `(x, z) ↦ ψ(Tr(x z))` of
`A` for the regular trace, and `eS = pairingCharacter ψ (adjointFixedTracePairing α)`, the
corresponding bicharacter of `S`. The statement asserts: assume that `K` is open in `Aˣ`, that
`α x = s x s⁻¹` for all `x ∈ A`, that `α` is semisimple as an `F`-linear map, that the Library's
`ExponentialProductStraighteningStatement F A` holds, that `π` is irreducible, that `P` is a test
pushforward (`SchwartzBruhat.IsTestPushforward`) of `subgroupSliceConjugation α K s` for `ν`
tensored with the restriction of `ρ` to `U_K`, that `D ∘ P` is the tensor product of
integration against `ν` and `T`, and that `eA` and `eS` are self-dual (`heS` for `eS`). Let
`d ∈ F` with `‖d‖ > 1` and `V` an open subset of `S` containing every nilpotent `x ∈ S` with
`1/‖d‖ ≤ ‖x‖ ≤ 1`. Then there are `ε > 0` and `b > 0` with the following property.

Let `0 < t ≤ ε` with `t < 1`, `normUnitCongruence t ⊆ K` in `Aˣ` and the closed ball of radius `t` of `S` contained in `U`,
and let
`M = normUnitCongruence t` in `Sˣ`. Let `Z ∈ S`, `B ≤ Sˣ`, and `O` a finite set of characters of
`L(S, t)` equal to `latticeCharacterOrbit heS L(S, t) B Z`, the characters `x ↦ eS(x, u Z u⁻¹)`
for `u ∈ B`. Let `τ` be a finite-dimensional smooth representation of `M` whose character at
`k = exp x`, `x ∈ L(S, t)`, is `∑_{χ ∈ O} χ(x)`. If `T` does not vanish on the extension along
`subgroupNormSlice` of the compact trace test `k ↦ tr τ(k)` of `M`, then some `Y` in
`conjugationCosetOrbit B (heS.annihilator L(S, t)) Z` (the points `u Z u⁻¹ + l`, `u ∈ B`, `l`
in the annihilator of `L(S, t)` under `eS`) has the property: if `‖Y‖ > b`, there is a nonzero
`a ∈ F` with `1/‖d‖ ≤ ‖a Y‖ ≤ 1` and `a Y ∈ V`.

`subgroupCompactTraceLocalization α K s ν ρ π hπ ψ P T` proves it when moreover `A` is proper
and a semisimple ring (`IsSemisimpleRing A`). For a nonarchimedean local field `F` the two
self-duality hypotheses hold by the Library's `isSelfDualBicharacter_pairingCharacter`, since
the regular trace form of a semisimple algebra in characteristic zero is nondegenerate, and so is
its restriction to `S` when `α` is semisimple (`adjointFixedTracePairing_nondegenerate`).

## The proof

The proof follows the Library's `cyclicCompactTraceLocalization`, with the inclusion of `K` in
`Aˣ` in place of the open embedding of `GL_n(E)`.

1. The regular trace form is invariant under conjugation by `Aˣ`
   (`isInvariantPairing_regularTraceForm`), so `eA` is conjugation invariant. The Library's
   `semisimpleTransverseEstimate` gives a continuous linear map `p : A → A` with values in `S`,
   the identity on `S`, with `p ∘ α = p`, and `C ≥ 0` with `‖x - p x‖ ≤ C ‖m α(x) m⁻¹ - x‖` for `m ∈ Sˣ` near `1`; the Library's
   `fixedTraceProjection` shows that `p` is adjoint to the inclusion `S → A` for `eS` and `eA`.
2. `subgroupCompactNormDescentWitness` (module `SubgroupCompactDescent`) gives `c`, `ε₀`, `dM`
   and, for a nonzero trace, a compact type `τ'` of `K' = subgroupNormUnit K r` with frequency
   orbit `O'` of a point `z ∈ A`, a slice intertwiner, a self-intertwiner at `y = s ι(m)` and
   fixed-vector transfer. The orbit matchings of `SubgroupNormOrbitMatching`
   (`subgroupSliceNormOrbitMatching` with `j` the inclusion of `S` and the projection `p`,
   `subgroupConjugateNormOrbitMatching`, `subgroupConjugateNormFixedOrbit`) give their radius
   bounds, and `exists_fixedVector_subgroupNormUnit` gives a level `r₀` inside `K` on which `π`
   has a nonzero fixed vector.
3. The annihilator `D₀` of `L(A, r₀)` under `eA` is compact. The Library's
   `projectedOrbitNearNilpotents`, applied to `p`, `d`, `D₀` and the preimage of `V` under `p`,
   gives `b₀` and `η`. The level `r` is half the minimum of `1`, `ε₀`, the matching bounds, the
   bound of `exists_normUnitCongruence_subset_subgroup` (so `normUnitCongruence r ⊆ K`) and
   `η / (max 1 ‖1‖ · c)`. Then `ε = min dM (min εS t₀)`, with `t₀` from the transverse estimate
   and `εS` the slice bound, and `b = b₀ · max 1 bA`, with `bA` a bound of the annihilator of
   `L(A, r)`.
4. Given the data, the slice matching gives `Y` in the orbit of `Z` with `p Y` in the coset orbit
   of `z`; the conjugate matching, with `γ = unitConjugationAlgEquiv y`, gives a point `X` of the
   coset orbit of `z` with `γ X` in it; the fixed matching gives `x ∈ D₀` and `g ∈ K` with
   `g x g⁻¹` in the coset orbit of `z`, a point of the conjugation saturation of `D₀`.
   `unitConjugation_mul_fixedUnit` identifies `γ` with `fixedUnitAdjoint α m`, so the transverse
   estimate applies to `γ`. The conjugation displacement estimate
   `normUnitConjugationDisplacement` and the preservation of the annihilator complete the
   hypotheses of `projectedOrbitNearNilpotents`, which gives the rescaling `a`.

## Origin

This is the compact trace localization step of the proof of Clozel's Lemma 12 in Clozel,
*Characters of non-connected, reductive p-adic groups*, Canad. J. Math. 39 (1987), §§3.6–3.7,
printed pp. 158–165 (https://doi.org/10.4153/CJM-1987-008-3), in the norm congruence form of the
Library's `cyclicCompactTraceLocalization`. Here the group is the open subgroup `K` itself: the
norm congruence levels of small radius lie in `K`, and the orbit matchings and the compact trace
witness are their versions for `K` from the modules `SubgroupNormOrbitMatching` and
`SubgroupCompactDescent`. The saturation step needs no cyclic components: conjugation by
`g ∈ K` maps the annihilator `D₀` into its saturation under `Aˣ`.
