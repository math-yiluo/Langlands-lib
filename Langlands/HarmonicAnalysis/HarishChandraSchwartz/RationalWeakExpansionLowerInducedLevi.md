# The lower induced representations on the standard Levi points

This module moves the lower induced representations `I^{M'}_{M'∩s·P}(s(π ⊗ z))` of
Waldspurger's Proposition V.1.1 from the rational points of the Levi scheme `M'` to the
subgroup `M'(F)` of `G(F)`. It also gives the unitary character by which the split component
of `M'` acts on them. The module contains definitions and fully proved lemmas. It introduces
no new proposition. Its last theorem assumes `LowerInducedRegularStatement` (module
`RationalWeakExpansionLowerInducedRegular`) as a hypothesis.

Source: J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), section V.1, proof of Proposition V.1.1
(printed p. 289). There, for `s` in the index set of the sum and `ω` a regular point of the
unitary orbit of a discrete series, the `M'`-maps `v ↦ v_s` take values in the irreducible,
pairwise non-isomorphic representations `I^{M'}_{M'∩s·P} sω`. The proof also notes that
"le caractère central de cette dernière représentation est unitaire", so that each map factors
through the weak Jacquet module `V^w_{P'}`. The present module provides these representations
on `M'(F)` together with the character by which the split component `A_{M'}` acts on them. The
explicit construction of that character is derived. `A_{M'}(F)` is
central in `M'(F)` and lies in `(s·M)(F)`, so it acts on the induced representation through the
inducing representation `sω`. There it acts by the conjugated twist character times the central
character of `π`, and both are unitary.

## Setting and notation

The setting and notation are those of `RationalWeakExpansionLowerInducedRegular`: `G` connected
reductive over a nonarchimedean local field `F`, a maximal split torus `i : T → G`, a generic
cocharacter `ν`, simple-root sets `I` and `I'`, `M(F) = standardLeviPoints i ν (rootSet i ν I)`,
`M' = lowerAmbient i ν (rootSet i ν I')` (the standard Levi scheme), a standard cocharacter `ζ`
for `I`, and a normalizer point `n` with `hn : conjugatedLevi … n ≤ standardLevi …`
representing `s`. `χs = lowerCocharacter i ν (rootSet i ν I') ζ n`, so `levi χs` is `(s·M)(F)`
inside the rational points of `M'`. `e = lowerLeviConjugation … n hn : M(F) ≃ (s·M)(F)` and
`sz = z ∘ e⁻¹` (`lowerUnramifiedCharacterConjugation`).
`leviRationalPointHomeomorph i ν I'` identifies the rational points of the Levi scheme `M'` with
the subgroup `M'(F) = levi i ν I'` of `G(F)`.

`(A, qA)` with `hA : IsCompatibleStandardSplitComponent i ν (rootSet i ν I') A qA` is a split
component of `M'` mapping into the torus `T`. `standardComponentHom hA : A(F) →* M'(F)` is its
inclusion.

## A general lemma on normalized induction

`Langlands.Aubert.General.normalizedInductionFunctor_central_apply`: let `G` be a locally
compact nonarchimedean group with a semidirect decomposition `P = M ⋉ U` and `U` closed. Let
`m ∈ M` be central in `G` and act on a smooth representation `A` of `M` by a scalar `c`. Then
`m` acts by `c` on the normalized induction of `A`. The proof evaluates at `x`. Since `m` is
central, `f(x m) = f(m x)`. The covariance of normalized induction gives
`f(m x) = δ^{1/2}(m) A(m) f(x)`, and the half modulus is `1` at central elements
(`closedHalfCharacter_eq_one_of_mem_center`).

## The split component in the lower Levi

- `torusPoint_mem_lowerLevi`: the image of a torus point under `Standard.leviTorusHom` lies in
  `levi χs`. The range of the torus lies in its centralizer (`range_le_torusCentralizer`), and
  that lies in the dynamic centralizer (`torusCentralizer_le_dynamicCentralizer`).
- `leviRationalPointHomeomorph_symm_standardComponentHom`: for `a ∈ A(F)`, the inverse of
  `leviRationalPointHomeomorph` sends `standardComponentHom hA a` to the torus point
  `leviTorusHom(qA(a))`. This holds because `leviTorusHom ≫ leviHom = i`
  (`Standard.leviTorusHom_comp`).
- `leviRationalPointHomeomorph_symm_standardComponentHom_mem_center`: that point is central in
  the rational points of `M'`. This follows from `standardComponentHom_commute`.
- `lowerComponentHom I' n hA : A(F) →* levi χs` sends `a` to that point, written `a'` below.
  `coe_lowerComponentHom` records its value.
- `lowerComponentCenterHom … hA : A(F) →* Subgroup.center M(F)` sends `a` to `e⁻¹(a')`. This
  value is central in `M(F)` because `a'` is central in the rational points of `M'`.

## The representations and the character

- `lowerComponentCharacter … π hA z c`, for a unitary unramified character `z` of `M(F)` and a
  unitary central character `c` of `π` (`UnitaryCentralCharacter`), is the character
  `a ↦ sz(a') · c(e⁻¹(a'))` of `A(F)`. By `norm_lowerComponentCharacter` it has absolute value
  `1`, because `z` and `c` are unitary.
- `lowerInducedLeviRepresentation … n hn π z` is the representation of `M'(F)` on the space of
  `lowerInducedRepresentation … n hn π z`. It is that representation composed with the inverse
  of `leviRationalPointHomeomorph i ν I'`, and it is a reducible abbreviation.
- `lowerInducedLeviRepresentation_standardComponentHom`: `standardComponentHom hA a` acts on
  `lowerInducedLeviRepresentation … z` by the scalar `lowerComponentCharacter … z c a`. The
  element `a'` is central in the rational points of `M'` and lies in `levi χs`, where it acts
  on `s(π ⊗ z)` by `sz(a') · π(e⁻¹(a'))`. Here `π(e⁻¹(a'))` is the scalar `c(e⁻¹(a'))`. The
  general lemma above then applies.
- `isEmpty_equiv_comp_of_surjective`: if two representations of `K` are not equivalent, their
  compositions with a surjective homomorphism `H →* K` are not equivalent.

## The family at a regular twist

`lowerInducedLevi_family_of_regular` takes the data of `LowerInducedRegularStatement` (a split
component `sc` of `M`, its image `CM`, and a Haar measure `mu` on `M(F) ⧸ CM`), a compatible
split component `hA` of `M'`, and representatives `R` of the Weyl indices. It assumes
`LowerInducedRegularStatement hG hi hν I I' hζ sc hs π mu`. Let `π` be square integrable
modulo `CM` and let `z` be a regular unitary twist (`z ∈ regularUnitaryTwists i ν I π.obj`).
Write `τ_s = lowerInducedLeviRepresentation … (R.normalizer s) (R.levi_le s) π z`. Then:

1. every `τ_s` is admissible;
2. every `τ_s` is irreducible;
3. `τ_s` and `τ_t` are not equivalent for `s ≠ t`;
4. there are characters `ψ_s : A(F) →* ℂˣ` of absolute value `1` such that
   `τ_s(standardComponentHom hA a) w = ψ_s(a) • w` for all `s`, `a` and `w`.

The first three items transport parts (1) and (3) of `LowerInducedRegularStatement` along
`leviRationalPointHomeomorph`, using `isAdmissible_comp_continuousMulEquiv`,
`Induction.isIrreducible_comp_of_surjective` and `isEmpty_equiv_comp_of_surjective`. For the
last item, `ψ_s = lowerComponentCharacter … z c`, where `c` is the unitary central character
contained in the square-integrability hypothesis.
