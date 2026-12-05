# Frequency orbit matching for norm congruence levels inside an open subgroup

The module `Langlands.BaseChange.SubgroupCharacter.SubgroupNormOrbitMatching` transfers the
Library's frequency orbit matching for compact types (`normOrbitIntertwining`) to the norm
congruence levels of a subgroup `K` of the unit group of an ultrametric normed algebra `A`. The
Library applies the matching to a group `H` into which all of `Aˣ` embeds openly
(`sliceNormOrbitMatching`, `conjugateNormOrbitMatching`, `conjugateNormFixedOrbit`). Those
results do not apply to `K`, because `Aˣ` does not embed into `K`. The intended case is
`A = M_n(F)` and `K = det⁻¹(N)` for an open subgroup `N` of finite index in `Fˣ`.

## Notation

For a normed ring `A` with ultrametric norm and `0 < r < 1`:

- `L(A, r)` is the closed ball of radius `r` about `0` in `A`, as an additive subgroup;
- `normUnitCongruence r ≤ Aˣ` is `{k : ‖k - 1‖ ≤ r}`, and `normUnitOpenSubgroup r` is the same
  group as an open subgroup of `Aˣ`;
- `subgroupNormUnit K r` (module `Langlands.BaseChange.SubgroupCharacter.SubgroupCompactDescent`)
  is the preimage of `normUnitCongruence r` in `K`, an open subgroup of `K`; when
  `normUnitCongruence r ⊆ K`, `subgroupNormUnitEquiv K r` is the isomorphism of topological
  groups `normUnitOpenSubgroup r ≃ₜ* subgroupNormUnit K r` that keeps each unit.

From the Library: `subgroupComapHom N f : f⁻¹(N) →* N` is the restriction of a homomorphism
`f`; `compactSliceRestriction K' ι : ι⁻¹(K') →* K'` is the restriction of `ι` to the preimage
of an open subgroup `K'`; `conjugateIntersection H' K' y` is the open subgroup of `K'` of the
`k` with `y⁻¹ k y ∈ H'`, and `conjugateIntersectionTransport H' K' y` is the map `k ↦ y⁻¹ k y`
from it to `H'`; `latticeCharacterOrbit he L B z` is the set of characters `x ↦ e(x, u z u⁻¹)` of
the lattice `L`, for `u ∈ B`; `conjugationCosetOrbit B L z` is the set of `u z u⁻¹ + l` with
`u ∈ B`, `l ∈ L`; `he.annihilator S` is the annihilator of a set `S` under the self-dual
bicharacter `e`.

## Transport of intertwiners

- `nonzeroIntertwiner_of_restrict f hρ hσ`: for groups `G`, `J`, a homomorphism `f : J →* G`,
  complex representations `ρ`, `σ` of `G` on `X`, `Y` and representations `ρ'`, `σ'` of `J` on
  the same spaces with `ρ' x = ρ (f x)` and `σ' x = σ (f x)` for all `x`, a nonzero intertwiner
  from `ρ` to `σ` gives a nonzero intertwiner from `ρ'` to `σ'` (the same linear map).
- `subgroupSliceIntertwining K hr hr₁ hrK f ι hι hιf τ σ`: let `A` be a normed ring with
  ultrametric norm, `K ≤ Aˣ`, `0 < r < 1` with `normUnitCongruence r ⊆ K` (`hrK`), `M` a
  topological group, `f : M →* Aˣ`, and `ι : M →* K` continuous with `ι m = f m` in `Aˣ` for all
  `m` (`hιf`). Let `τ` be a representation of `K' = subgroupNormUnit K r` on `X` and `σ` a
  representation of `M` on `Y`. Put `E = subgroupNormUnitEquiv K r`, `N = normUnitCongruence r`
  (as a subgroup of `normUnitOpenSubgroup r`), `J = f⁻¹(N)` and `J' = ι⁻¹(K')`. A nonzero
  intertwiner from `τ ∘ compactSliceRestriction K' ι` to `σ` restricted to `J'` gives a nonzero
  intertwiner from `τ ∘ E ∘ subgroupComapHom N f` to `σ` restricted to `J`. Indeed `J = J'`
  through `hιf`, and the two pulled-back representations agree there.
- `subgroupConjugateIntertwining K hr hr₁ hrK hq hq₁ hqK β y hβ ρ σ`: with `K` and `r` as before,
  a second radius `0 < q < 1` with `normUnitCongruence q ⊆ K` (`hqK`), `y ∈ K` and
  `β : Aˣ →* Aˣ` with `β g = y⁻¹ g y` for all `g` (`hβ`). Let `ρ` be a representation of
  `K' = subgroupNormUnit K r` on `X` and `σ` one of `L' = subgroupNormUnit K q` on `Y`, with
  `E₁`, `E₂` the isomorphisms `subgroupNormUnitEquiv` at `r` and `q`. Put
  `J' = conjugateIntersection L' K' y`, `φ = β` restricted to `normUnitOpenSubgroup r`,
  `N = normUnitCongruence q` and `J = φ⁻¹(N)`. A nonzero intertwiner from `ρ` restricted to `J'`
  to `σ ∘ conjugateIntersectionTransport L' K' y` gives a nonzero intertwiner from `ρ ∘ E₁`
  restricted to `J` to `σ ∘ E₂ ∘ subgroupComapHom N φ`.

Both transports are instances of `nonzeroIntertwiner_of_restrict`, along the map from `J` to
`J'` that keeps each unit.

## Fixed vectors on small levels

`exists_fixedVector_subgroupNormUnit K hK π hπ hirr ε hε`: let `A` be a complete normed ring
with ultrametric norm, `K ≤ Aˣ` open (`hK`), and `π` a smooth (`hπ`) irreducible (`hirr`)
complex representation of `K` on `W`. For every `ε > 0` there is `0 < r < 1` with `r ≤ ε`,
`normUnitCongruence r ⊆ K`, and nonzero vectors of `W` fixed by `subgroupNormUnit K r`. The
proof picks a nonzero vector `w` (an irreducible representation has a nonzero space), an open
subgroup `U` of `K` fixing `w`, and, since `U` is a neighbourhood of `1` in `Aˣ`, a radius `s`
with `normUnitCongruence s ⊆ U` (the Library's `exists_normUnitCongruence_subset`); it takes
`r = min s ε`.

## Slice matching

`SubgroupSliceNormOrbitMatchingStatement KB j p heA heB` has as parameters a nontrivially
normed field `F`; normed `F`-algebras `A` and `B` with ultrametric norms; a subgroup `KB` of
`Bˣ`; an `F`-algebra homomorphism `j : A → B`; an additive homomorphism `p : B → A`; and
self-dual bicharacters `eA` of `A` and `eB` of `B` with witnesses `heA`, `heB`. Two universe
parameters fix the universes of the representation spaces `X` and `Y`. It asserts: if `p` is
continuous and `eA (p x) y = eB x (j y)` for all `x ∈ B`, `y ∈ A`, then there are `εA, εB > 0`
such that for all radii `0 < r ≤ εA` and `0 < s ≤ εB`, both less than `1`, with
`normUnitCongruence s ⊆ KB`, the following holds. Put `M = normUnitCongruence r` in `Aˣ`,
`K' = subgroupNormUnit KB s` and `E = subgroupNormUnitEquiv KB s`. Let `ι : M →* KB` be a
continuous homomorphism with `ι m = j(m)` in `Bˣ` for all `m`, and `J = ι⁻¹(K')`. Let `τ` and `σ`
be smooth finite-dimensional complex representations of `K'` on `X` and of `M` on `Y`. Let
`HA ≤ Aˣ`, `HB ≤ Bˣ`, `zA ∈ A`, `zB ∈ B`, and let `OA`, `OB` be finite sets of characters of
`L(A, r)` and `L(B, s)` equal to `latticeCharacterOrbit heA L(A, r) HA zA` and
`latticeCharacterOrbit heB L(B, s) HB zB`. Assume that the character of `σ` at `k ∈ M` with
`k = exp x`, `x ∈ L(A, r)`, is `∑_{χ ∈ OA} χ(x)`, and that the character of `τ` at `E k`, for `k`
in `normUnitOpenSubgroup s` with `k = exp x`, `x ∈ L(B, s)`, is `∑_{χ ∈ OB} χ(x)`. If there is a
nonzero intertwiner from `τ ∘ compactSliceRestriction K' ι` to `σ` restricted to `J`, then some
`y ∈ conjugationCosetOrbit HB (heB.annihilator L(B, s)) zB` has
`p y ∈ conjugationCosetOrbit HA (heA.annihilator L(A, r)) zA`.

`subgroupSliceNormOrbitMatching KB j p heA heB` proves it when moreover `F` is proper with
ultrametric norm and characteristic zero, `A` and `B` are proper, finite-dimensional, second
countable, with a compact open exhaustion (`CompactOpenExhaustion`), and `A`, `Aˣ`, `B`, `Bˣ`
carry their Borel σ-algebras. The proof takes `εA'` and `εB` from `normOrbitIntertwining` for
the pair `A`, `B` and a radius `d > 0` such that `j` maps the ball of radius `d` into the
convergence ball of the exponential series of `B`; it puts `εA = min (d/2) εA'`. Given the
data, `subgroupSliceIntertwining` (with `f` the restriction of `Units.map j` to `M`) moves the
intertwiner to `normUnitOpenSubgroup s`; since the groups are compact, the Library's
`nonzeroCompactIntertwiner_reverse` reverses its direction; `normOrbitIntertwining`, with the
identity automorphism of `B` as saturation witness, gives the matching frequencies.

## Conjugate matching

`SubgroupConjugateNormOrbitMatchingStatement K he` has as parameters a nontrivially normed field
`F`, a normed `F`-algebra `A` with ultrametric norm, a subgroup `K` of `Aˣ` and a self-dual
bicharacter `e` of `A` with witness `he`. Two universe parameters fix the universes of `X` and
`Y`. It asserts that there is `ε > 0` such that for all radii `0 < r, s ≤ ε`, both less than
`1`, with `normUnitCongruence r ⊆ K` and `normUnitCongruence s ⊆ K`, every `y ∈ K` and every
`F`-algebra automorphism `γ` of `A` with `γ⁻¹(g) = y⁻¹ g y` for all units `g` and
`e (γ x) (γ z) = e x z` for all `x, z`, the following holds. Put `K₁ = normUnitOpenSubgroup r`,
`H₁ = normUnitOpenSubgroup s`, `K' = subgroupNormUnit K r`, `H' = subgroupNormUnit K s`, `EK`
and `EH` the isomorphisms `subgroupNormUnitEquiv` at `r` and `s`, and
`J = conjugateIntersection H' K' y`. Let `ρ`, `σ` be smooth finite-dimensional complex
representations of `K'` on `X` and of `H'` on `Y`; `B₁, B₂ ≤ Aˣ`; `z₁, z₂ ∈ A`; and `O₁`, `O₂`
finite sets of characters equal to `latticeCharacterOrbit he L(A, r) B₁ z₁` and
`latticeCharacterOrbit he L(A, s) B₂ z₂`. Assume the character of `ρ` at `EK k`, for `k ∈ K₁`
with `k = exp x`, `x ∈ L(A, r)`, is `∑_{χ ∈ O₁} χ(x)`, and the character of `σ` at `EH k`, for
`k ∈ H₁` with `k = exp x`, `x ∈ L(A, s)`, is `∑_{χ ∈ O₂} χ(x)`. If there is a nonzero
intertwiner from `ρ` restricted to `J` to `σ ∘ conjugateIntersectionTransport H' K' y`, then
some `x ∈ conjugationCosetOrbit B₂ (he.annihilator L(A, s)) z₂` has
`γ x ∈ conjugationCosetOrbit B₁ (he.annihilator L(A, r)) z₁`.

`subgroupConjugateNormOrbitMatching K he` proves it under the hypotheses on `F` and `A` of the
slice matching. It takes `ε₁`, `ε₂` from `normOrbitIntertwining` for the pair `A`, `A` and
`ε = min ε₁ ε₂`. Given the data, `subgroupConjugateIntertwining` with `β = Units.map γ⁻¹` moves
the intertwiner to `normUnitOpenSubgroup r` and `normUnitOpenSubgroup s`, and
`normOrbitIntertwining` with the algebra map `γ⁻¹`, the adjoint `p = γ` (the invariance of `e`
gives `e (γ x) z = e x (γ⁻¹ z)`) and `γ⁻¹` as saturation witness gives the frequencies.

`SubgroupConjugateNormFixedOrbitStatement K he` has the same parameters, with one universe
parameter for `X`. It asserts that there is `ε > 0` such that for all `r`, `s`, `y`, `γ` as
above (with both levels in `K`), every smooth finite-dimensional complex representation `ρ` of
`K'` on `X`, every `B ≤ Aˣ`, `z ∈ A` and finite set `O` of characters equal to
`latticeCharacterOrbit he L(A, r) B z`, with the character of `ρ` at `EK k` equal to
`∑_{χ ∈ O} χ(x)` for `k ∈ K₁`, `k = exp x`, `x ∈ L(A, r)`: if `ρ` has a nonzero vector fixed by
`J = conjugateIntersection H' K' y`, then some `x ∈ he.annihilator L(A, s)` has
`γ x ∈ conjugationCosetOrbit B (he.annihilator L(A, r)) z`.

`subgroupConjugateNormFixedOrbit K he` proves it under the same hypotheses, from the conjugate
matching with `σ` the trivial one-dimensional representation of `H'`, whose character is `1`,
the sum over the orbit `{x ↦ e(x, 0)} = latticeCharacterOrbit he L(A, s) ⊥ 0`. A fixed vector
gives a nonzero intertwiner from the trivial representation to `ρ` on `J` (the Library's
`nonzeroTrivialIntertwiner_of_fixedVectors`), reversed by `nonzeroCompactIntertwiner_reverse`
since `J` is compact. The coset orbit of `0` under the trivial group is the annihilator itself.

## Origin

These are the frequency matchings in Clozel, *Characters of non-connected, reductive p-adic
groups*, Canad. J. Math. 39 (1987), Lemma 9 and its applications in §§3.6–3.7, printed
pp. 158–164 (https://doi.org/10.4153/CJM-1987-008-3), in the norm congruence form of the
Library. The Library states them for a group containing all of `Aˣ`; here the group is the
subgroup `K` itself. The norm congruence subgroups of small radius lie in `K` when `K` is open,
so the same arguments apply after replacing the image of a congruence subgroup under an
embedding of `Aˣ` by its preimage in `K` (`subgroupNormUnit`).
