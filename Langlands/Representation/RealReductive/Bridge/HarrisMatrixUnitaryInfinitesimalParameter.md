# The Harish-Chandra parameter of a Harris matrix realization in coordinates

Module `Langlands.Representation.RealReductive.Bridge.HarrisMatrixUnitaryInfinitesimalParameter`,
namespaces `Langlands.Archimedean.VermaShifted` (first section) and `Langlands.RealReductive`.

Let `R₀ = (clozelNoncompactUnitary n).zeroReductive (clozelNoncompactUnitary_isInnerType n)`, with
diagonal compact Cartan subalgebra `𝔱 = harrisDiagonalCartan n`, whose elements are the `diag(i t)`
with `t ∈ ℝⁿ` (module `…Bridge.HarrisMatrixUnitaryCompactCartan`). The complexified Lie algebra
`𝔤_ℂ` of `R₀` is identified with `∏_{Unit} 𝔤𝔩_n(ℂ) = HarrisUnitaryLieAlgebra n Unit` by
`φ = harrisZeroLieEquiv n` (module `…Bridge.HarrisMatrixUnitaryComplexLieAlgebra`). For a Harris
matrix realization `T`, the module `…Bridge.HarrisMatrixUnitaryHarishChandraModule` defines the
Lie action `harrisZeroLieAction T` of `𝔤_ℂ` on the Harish-Chandra space of the representation of
`⁰G` (`R₀`'s group) defined by `T`. It also gives the identification
`harrisZeroHarishChandraEquiv T` of that space with the finite vectors `Vfin T` of `T`.

The main result, `harrisDiagonalForm_eq_add_gradingRho`, computes the Harish-Chandra parameter of
`T` in diagonal coordinates. Let `T` have nonzero finite vectors. Let `χ` be a character of the
centre `Z(𝔤_ℂ) = R₀.envelopingCenter` that is the infinitesimal character of the diagonal form of
`w : Fin n → ℂ` for the roots positive on that form (`IsInfinitesimalCharacterOfParameter`, module
`…RealReductive.DiscreteSeriesParameter`). Let `Z(𝔤_ℂ)` act on the Harish-Chandra module of `T`
by `χ`. Let `ξ` be a finite-dimensional module of `∏_{Unit} 𝔤𝔩_n(ℂ)` with the infinitesimal
character of `T.lie` (`HasCommonInfinitesimalCharacter`). Let `c : Fin n → ℤ` be injective with
`c b < c a ↔ Re w_b < Re w_a`, and let `v` be a highest weight vector of `ξ` of weight `ν` for the
order of `c` (`Kostant.IsProductHighestWeightVectorFor`: killed by the `E_ab` with `c a > c b`).
Then **`w = ν + ρ_c`**, with `ρ_c = ½ Σ_{c b < c a} (e_a - e_b)`.

The theorem has no hypothesis `0 < n`; for `n = 0` both sides are the empty vector.

## The reordered upper triangular order

- `VermaShifted.upperCharacter_action_perm n π mu A v hu hd z`: let `A : U(𝔤𝔩_n(ℂ)) → End V`
  be an algebra map and `v` a vector killed by the `E_{π p, π q}` with `p < q`, on which
  `E_{π p, π p}` acts by `mu p`. Then the centre acts on `v` by `upperCharacter n mu`, the central
  character of the upper triangular highest weight `mu` (module
  `…Archimedean.UpperVermaCharacter`). Proof: apply `upperCharacter_action` to `A` composed with
  conjugation by the permutation matrix of `π` (`conjLieB_permUnit_single`). That conjugation
  fixes the centre (`envMap_conjLieB_permUnit`).

## Gradings and their half sums

- `gradingSortPerm c`: a permutation listing `c` in decreasing order (`Tuple.sort` of `-c`).
  `gradingSortPerm_strictAnti hc`: for injective `c`, `c ∘ gradingSortPerm c` is strictly
  decreasing.
- `gradingRho c`: **`ρ_c = ½ Σ_{c b < c a} (e_a - e_b)`**, the half sum of the roots positive
  for `c`, as a vector in `ℂⁿ`.
- `gradingRho_apply c j`: `(ρ_c)_j = ½ (#{b | c b < c j} - #{a | c j < c a})`.
- `gradingRho_gradingSortPerm hc p`: in the decreasing order `σ = gradingSortPerm c`,
  `(ρ_c)_{σ p} = (n - 1)/2 - p = ComplexPlaceParameter.rho n p`, the standard `ρ`. The two
  counts are `n - 1 - p` and `p`, because `c ∘ σ` is strictly decreasing.

## Integrality and sorted lists

- `exists_nat_sub_eq_of_single_apply_eq_zero σ hv hd hab hx`: **in a finite-dimensional
  `𝔤𝔩_n(ℂ)`-module, a nonzero vector of weight `ν` killed by `E_ab` (`a ≠ b`) has
  `ν_a - ν_b ∈ ℕ`.** This is the `𝔰𝔩₂`-triple argument `GLReynolds.sl2_nat`, applied to
  `E_ab`, `E_ba` and `E_aa - E_bb` (`GLReynolds.sl2_rel`).
- `eq_of_perm_ofFn_of_strictAnti_re h hf hg`: two lists `f, g` of complex numbers that are
  permutations of each other, both with strictly decreasing real parts, are equal
  (`List.Perm.eq_of_pairwise`).

## Enveloping algebras along Lie algebra equivalences

- `lift_enveloping_apply e π u`: for a Lie algebra equivalence `e : 𝔩 ≅ 𝔩'`, acting by
  `UniversalEnvelopingAlgebra.lift π` on `U(e) u` (`LieEnvelopingEquiv.enveloping e`) is acting
  by the lift of `π ∘ e` on `u`. The two algebra maps agree on generators.
- `harrisUnitLieEquiv n`: `∏_{Unit} 𝔤𝔩_n(ℂ) ≅ 𝔤𝔩_n(ℂ)` (`Kostant.unitMatrixLieEquiv n`).
  `harrisUnitLieEquiv_symm_single`: `E_ab` corresponds to `harrisRootVector () a b`.

## The parameter from a common central character

`eq_add_gradingRho_of_central hc hw ρ hw₀ hu hd ξ hv hcent`: **let `c : Fin n → ℤ` be
injective (`hc`) and let `c b < c a → Re w_b < Re w_a` for all `a, b` (`hw`). Let `ρ` be a module
of `∏_{Unit} 𝔤𝔩_n(ℂ)` with a vector `w₀ ≠ 0` killed by the `E_ab` with `c b < c a`, on which
`E_aa` acts by `w_a - (ρ_c)_a`. Let `v` be a highest weight vector of weight `ν` for the order of
`c` in a finite-dimensional module `ξ`. Suppose every central `z ∈ U(∏_{Unit} 𝔤𝔩_n(ℂ))` acts on
`v` and on `w₀` by the same scalar. Then `w = ν + ρ_c`.**

The injectivity of `c` cannot be dropped. For `n = 2` and `c = 0` the raising conditions are
empty and `ρ_c = 0`. In the symmetric square of the standard module, `v = e₁²` has weight
`(2, 0)` and `w₀ = e₁e₂` has weight `(1, 1)`. The centre acts on both by the same scalar, yet
`(1, 1) ≠ (2, 0)`.

Proof. Let `σ = gradingSortPerm c`. By `hv`, the `E_ab` with `c b < c a` kill `v` and `E_aa`
acts on `v` by `ν_a`.

1. Transport each central `ζ` of `U(𝔤𝔩_n(ℂ))` to the centre of `U(∏_{Unit} 𝔤𝔩_n(ℂ))` along
   `harrisUnitLieEquiv n` (`LieEnvelopingEquiv.center`). By `hcent`, it acts on `v` and `w₀` by a
   common scalar. By `upperCharacter_action_perm` for `σ`, applied to `v` and to `w₀`, that
   scalar is both `upperCharacter n (ν ∘ σ) ζ` and `upperCharacter n ((w - ρ_c) ∘ σ) ζ`. Hence
   `upperCharacter n (ν ∘ σ) = upperCharacter n ((w - ρ_c) ∘ σ)`.
2. By `upperCharacter_eq_iff` (Harish-Chandra's theorem for `𝔤𝔩_n(ℂ)`), the lists
   `(ν_{σ p} + ρ_p)_p` and `(w_{σ p} - (ρ_c)_{σ p} + ρ_p)_p` are permutations of each other.
   Here `ρ_p = ComplexPlaceParameter.rho n p`. By `gradingRho_gradingSortPerm`, the second list
   is `(w_{σ p})_p`.
3. Both lists have strictly decreasing real parts. For `w ∘ σ`, this holds because `c ∘ σ` is
   strictly decreasing and `Re w` is ordered like `c`. For `p < q`, `E_{σ p, σ q}` kills `v`, so
   `ν_{σ p} - ν_{σ q} ∈ ℕ` by `exists_nat_sub_eq_of_single_apply_eq_zero`. Since
   `ρ_p - ρ_q = q - p > 0`, the first list is strictly decreasing too.
4. By `eq_of_perm_ofFn_of_strictAnti_re`, `ν ∘ σ + ρ = w ∘ σ`. Since `ρ = ρ_c ∘ σ`, this gives
   `w = ν + ρ_c`.

## Restriction to the compact part

`IsInfinitesimalCharacterOfParameter` is stated on `𝔱 ∩ 𝔨`, through the inclusion
`compactPartInclusion 𝔱 : 𝔱 ∩ 𝔨 → 𝔱`.

- `harris_mem_rootSpace_compactPart`: a root vector for `𝔱` and a root `α` is a root vector for
  `𝔱 ∩ 𝔨` and the restriction of `α`.
- `RealReductiveGroup.compactPartInclusion_surjective R h`: for any real reductive group, if
  `𝔥 ⊆ 𝔨` then the inclusion `𝔥 ∩ 𝔨 → 𝔥` is onto. `harris_compactPartInclusion_surjective`: the
  case of `𝔱` (`isCompactCartan_harrisDiagonalCartan`).
- `RealReductiveGroup.rho_image_comp hf hΔ`: for a surjective linear map `f` and a finite set `Δ`
  of forms, `ρ` of the set `{α ∘ f | α ∈ Δ}` is `ρ_Δ ∘ f`. Restriction along `f` is injective
  on forms, so the `finsum` over the image is the `finsum` over `Δ` (`finsum_mem_image`).
- `RealReductiveGroup.rho_image_compactPartInclusion_apply R h hΔ X`: if `𝔥 ⊆ 𝔨`, `ρ` of the
  restrictions to `𝔥 ∩ 𝔨` of a finite set `Δ` of forms on `𝔥`, evaluated at `X`, is
  `ρ_Δ(X)`.

## The diagonal coordinates of the parameter

- `harris_positiveRootsOfForm_eq hcw`: for `c` ordered like `Re w`, the roots positive on the
  diagonal form of `w` are the `e_a - e_b` with `c b < c a`
  (`mem_positiveRootsOfForm_harrisDiagonalForm`). `harris_positiveRootsOfForm_finite w`: this set
  is finite (`positiveRootsOfForm_harrisDiagonalForm`).
- `harris_rho_positiveRootsOfForm hcw`: **`ρ` of these roots is the diagonal form of `ρ_c`**
  (`rho_image_harrisDiagonalRoot`; `gradingRho c` is the coefficient vector that lemma gives).
- `harris_parameter_sub_rho_apply hcw a X hX`: at `X ∈ 𝔱 ∩ 𝔨` over `diag(i e_a)`, the restricted
  form of `w` minus `ρ` of the restricted positive roots is `(w_a - (ρ_c)_a) i`. Both forms are
  evaluated with `harrisDiagonalForm_element`.
- `harrisZeroLieHom_one_tmul_harrisDiagonalElement_single a`: `φ(1 ⊗ diag(i e_a)) = i E_aa`.
  `harrisZeroLieEquiv_symm_harrisRootVector_self a`: `φ⁻¹(E_aa) = -i ⊗ diag(i e_a)`.
- `lift_harrisZeroLieAction_comp_symm T`: the enveloping action of `harrisZeroLieAction T ∘ φ⁻¹`
  is the enveloping action of `T.lie`, conjugated by the identification of the Harish-Chandra
  space with `Vfin T`. The two algebra maps agree on generators by
  `coe_harrisZeroLieAction_apply`.
- `apply_center_enveloping_harrisZeroLieEquiv_symm T χ hT z hs`: if `Z(𝔤_ℂ)` acts on the
  Harish-Chandra module of `T` by `χ`, `Vfin T` is nontrivial, and a central `z` of
  `U(∏_{Unit} 𝔤𝔩_n(ℂ))` acts on `Vfin T` by `s`, then `χ` takes the value `s` at the element of
  `Z(𝔤_ℂ)` corresponding to `z` (`LieEnvelopingEquiv.center` of `U(φ⁻¹)`). The two scalars act
  equally on a nonzero vector, by the previous item and `lift_enveloping_apply`.

**`harrisDiagonalForm_eq_add_gradingRho T w χ hχ hT ξ hξ hc hcw hv`.** Proof. Unfolding `hχ`
gives a module `ρ` of `𝔤_ℂ` and a vector `w₀ ≠ 0` with three properties: `w₀` is killed by the
root spaces of the restricted positive roots; `1 ⊗ X` acts on it by `(λ - ρ_Δ)(X)` for
`X ∈ 𝔱 ∩ 𝔨`; and `Z(𝔤_ℂ)` acts on it by `χ`. Apply `eq_add_gradingRho_of_central` to `ρ ∘ φ⁻¹`
and `w₀`:

- If `c b < c a`, then `e_a - e_b` is a positive root and `φ⁻¹(E_ab)` lies in its root space
  (`mem_rootSpace_harrisDiagonalRoot_iff`). Restricting to `𝔱 ∩ 𝔨`
  (`harris_mem_rootSpace_compactPart`) shows that `φ⁻¹(E_ab)` kills `w₀`.
- Write `φ⁻¹(E_aa) = -i ⊗ diag(i e_a)` and take `X ∈ 𝔱 ∩ 𝔨` over `diag(i e_a)`. Then
  `E_aa` acts on `w₀` by `-i · (w_a - (ρ_c)_a) i = w_a - (ρ_c)_a`
  (`harris_parameter_sub_rho_apply`).
- For a central `z`, `hξ` gives a scalar `s` by which `z` acts in `ξ` and through `T.lie`. Then
  `ρ(φ⁻¹ z) w₀ = χ(z₀) w₀ = s w₀`, where `z₀` is the element of `Z(𝔤_ℂ)` corresponding to `z`
  (`lift_enveloping_apply`, `apply_center_enveloping_harrisZeroLieEquiv_symm`).

The three lemmas `harris_parameter_sub_rho_apply`, `lift_harrisZeroLieAction_comp_symm` and
`apply_center_enveloping_harrisZeroLieEquiv_symm` are compiled with a raised heartbeat limit
(`set_option maxHeartbeats 1600000`).

## References

- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986, §VIII.5, Lemma 8.17 and Theorem 8.18, printed pp. 219–221
  (the infinitesimal character of a Harish-Chandra parameter), and Chapter IX (roots and `ρ` for
  a compact Cartan subalgebra).
