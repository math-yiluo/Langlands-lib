# The compact translation of a c-integral at a representative in `K`

The module `RationalWeakExpansionFactorCompact` reads one factor of the c-map on fixed compact
pictures: `cFactorOnCompact` is the composite of `cFactorCompactTranslation`, the actual
compact integral and `cFactorCompactRestriction` (`cFactorOnCompact_eq`). The first map,
written `Lc` below, translates a compact-picture section of `Ind_P^G(B)` by the inverse of the
normalizer lift `n` of `s` and returns a compact-picture section of the induction from `s·P` of
the conjugate `ⁿB` of `B`. This module evaluates `Lc` when `n` lies in the compact open subgroup
`K` of the compact pictures. In that case `Lc` is the left translate `k ↦ v(n⁻¹ k)` on `K`. It
does not depend on the unramified twist, it is bijective, and it preserves the compact pairings
with the duals.

## Source

Waldspurger, *La formule de Plancherel pour les groupes p-adiques d'après Harish-Chandra*
(2003), V.1, printed pp. 288–289 (one-based PDF pp. 54–55; `waldspurger-2003-plancherel`,
SHA-256 `4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`). The display
defining `c_{P'|P}(s, ω)` applies the standard integrals to `λ(s)v` and `λ(s)v̌`, where `λ(s)`
is left translation by `s`. Waldspurger's maximal compact subgroup `K` fixes a special point of
the apartment of `A_0` (I.1, printed p. 240, one-based PDF p. 6). For such a `K` every element
of the Weyl group has a representative in `K` (Bruhat–Tits). For a representative in `K`, left
translation in the compact picture is the translation of the section on `K` stated here. The
evaluation, the bijectivity and the invariance of the pairing are derived lemmas. The source
does not state them separately.

## Setting

As in `RationalWeakExpansionFactorCompact`:

- `F` is a nonarchimedean local field, `G` a connected reductive group over `F` (`hG`), affine
  and locally of finite type, with a maximal split torus `i : T → G` (`hi`) and a cocharacter
  `ν` of `T` that pairs nontrivially with every relative root (`hν`).
- `I` and `I'` are finite sets of simple roots, `M = M_I` and `M' = M_{I'}` the standard Levi
  subgroups, `ζ` a standard cocharacter for `I` (`hζ`), `n` a point of the normalizer of the
  torus with `n M n⁻¹ ⊆ M'` (`hn`), and `α` a cocharacter with Levi subgroup `M'` (`hα`). The
  auxiliary cocharacter is `ψ_α = aux(α, n·ζ)`, and `s·P = P(n·ζ)` has Levi subgroup `n M n⁻¹`.
- `K` is a compact open subgroup of `G(F)` (`hK`) such that `(P_∅, K)` is an Iwasawa pair
  (`hPK`). `B` is a smooth representation of `M(F)`, and `ⁿB = conjugateRep … B` is the
  representation `m ↦ B(n⁻¹ m n)` of the Levi subgroup of `ψ_α`.
- `z` is an unramified character of `M(F)`. `Lc B z = cFactorCompactTranslation … B z` maps
  `CompactInductionPicture` of `Ind_{P}^G(B)` (at `K`) to `CompactInductionPicture` of the
  induction of `ⁿB` from `s·P` (at `K`).
- `representativeTranslate n K hnK k` is the point `n⁻¹ k` of `K`, for `n ∈ K` (`hnK`).

## Statements

- `factorTranslatedSection_eval`: for a section `f` of the normalized induction
  `Ind_P^G(B ⊗ z)`, the image of `f` under the left translation `factorTranslation`, the Levi
  normalization `normalizedInductionLeviEquiv` and the coefficient identification
  `inducedLeviLinearEquiv (factorConjugateTwistEquiv …)` takes the value `f(n⁻¹ x)` at every
  `x ∈ G(F)`.
- `cFactorCompactTranslation_apply`: `Lc B z v` is the compact picture `compactEquiv` of that
  image of the inverse compact picture of `v`.
- `cFactorCompactTranslation_eval_of_mem`: if `n ∈ K`, then `(Lc B z v)(k) = v(n⁻¹ k)` for
  every `k ∈ K`.
- `cFactorCompactTranslation_bijective`: `Lc B z` is bijective.
- `compactPictureDualPairing_cFactorCompactTranslation`: let `n ∈ K`. Let `s` be a
  compact-picture section of `Ind_P^G(B)` and `v̌` one of `Ind_P^G(B^∨)`. Let `u` be a
  compact-picture section of the induction of `(ⁿB)^∨` from `s·P` with `u(k) = v̌(n⁻¹ k)` as
  functionals on the space of `B`, for every `k ∈ K`. Then
  `⟨Lc s, u⟩_K = ⟨s, v̌⟩_K` for the pairings `compactPictureDualPairing`
  (`⟨φ, φ̌⟩ = ∫_K φ̌(k)(φ(k)) dk` against the Haar probability measure of `K`).

## Proof

`factorTranslatedSection_eval` and `cFactorCompactTranslation_apply` hold by definition: the
left translation `factorTranslation` (the Library's `inductionConjugationIsoApp`) is
`f ↦ f(n⁻¹ ·)`, and the Levi normalization and the coefficient identification do not change the
underlying function.

For `cFactorCompactTranslation_eval_of_mem`, write `Lc B z v` by
`cFactorCompactTranslation_apply`. `compactEquiv_eval` evaluates the compact picture at
`k ∈ K` as the value of the section at `k`. By `factorTranslatedSection_eval` that value is the
value of the inverse compact picture of `v` at `n⁻¹ k`. Since `n⁻¹ k ∈ K`,
`unramifiedNormalizedInductionCompactEquiv_symm_mul` with the parabolic factor `1` gives
`v(n⁻¹ k)`.

`cFactorCompactTranslation_bijective`: by definition `Lc B z` is the composite of the linear
equivalences listed in `cFactorCompactTranslation_apply`.

`compactPictureDualPairing_cFactorCompactTranslation`: by the evaluation and the hypothesis on
`u`, the integrand of the left side at `k` is the integrand of the right side at `n⁻¹ k`. The
Haar measure of `K` is left invariant (`integral_mul_left_eq_self`, with the Borel structure
and the measurable multiplication of the subgroup `K`), so the two integrals agree.
