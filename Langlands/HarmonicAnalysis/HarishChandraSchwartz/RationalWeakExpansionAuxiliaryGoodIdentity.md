# The dual identity of the continued c-factors from a good open set

The module `RationalWeakExpansionAuxiliaryContinuedIdentity` proves the dual identity for the
continued compact c-factors (`sum_continuedFactor_dualFamily`). It assumes its hypotheses at
every point of a nonempty open set `D` of unramified characters of `M_I(F)`. The module
`RationalWeakExpansionAuxiliaryGoodDomain` proves those hypotheses pointwise. This module produces
such a set `D` and states the identity with the pointwise hypotheses discharged.

## Source

Waldspurger, *La formule de Plancherel pour les groupes p-adiques d'après Harish-Chandra*
(2003), `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`. One-based PDF page =
printed page − 234.

- V.1.1 (4), printed pp. 291–292: the constants of the weak expansion at regular points.
- Théorème IV.1.1, printed p. 278: the intertwining integrals converge on a cone of unramified
  parameters, and the operators they define are rational.

The source does not state the results of this module. They are derived lemmas for the proof of
V.1.1 (4). The source proves (4) through asymptotics in `a ∈ A_{M'}`. Here the comparison is
made on an open set of parameters where the integrals converge and is then continued in the
parameter (`sum_continuedFactor_dualFamily`).

## Notation

`θ_s(y) = thetaCharacterTransport (Φ y)` has point character `m ↦ (Φ y)(n⁻¹ m n)` on the Levi
of `θ_s`, where `Φ` reads the scheme character on `M_I(F)`.
`chainDomain` (module `RationalWeakExpansionChainDomain`) is the
convergence domain of the four standard integrals of the test-vector chain for the conjugates of
`B` and of `B^∨` to the Levi of `θ_s`. `ψ₊` is the auxiliary cocharacter of `θ_s` and `ζ'`, `ⁿB`
the conjugate of `B` to its Levi, and `par₊ y` the auxiliary parameter of `y`.

## Contents

### A good open set (section `Good`)

- `isOpen_chainDomainPreimage`: the set of `y` with `θ_s(y)` in the interior of `chainDomain` is
  open.
- `chainDomainPreimage_nonempty`: it is nonempty when the interior of `chainDomain` is nonempty.
- `mem_chainDomain_of_mem_interior`, `mem_chainDomain_of_mem_preimage`: points of the interior,
  and parameters in the preimage of the interior, give points of `chainDomain`.
- `isOpen_chainDomainPreimage_inter`, `chainDomainPreimage_inter_nonempty`: the intersection of
  this preimage with an open set is open, and with a dense set is nonempty.
- `exists_chainDomain_subset_of_dense`: if `chainDomain` has nonempty interior, every dense open
  set `O` of parameters contains a nonempty open set `D` with `θ_s(y) ∈ chainDomain` for every
  `y ∈ D`.
- `exists_dense_factorIrreducible_pos`: `exists_dense_factorIrreducible` for `ψ₊`.
- `exists_goodDomain`: let `B` be an irreducible representation of `M_I(F)`, square integrable
  modulo `C_M`, such that `chainDomain` has nonempty interior. Then there is a nonempty open set
  `D` of parameters such that for every `y ∈ D`, `θ_s(y)` lies in `chainDomain`, and the
  normalized inductions of the twist of `ⁿB` by `par₊ y` from `P(θ_s)` and from `P(ψ₊)` are both
  irreducible.

### The identity (section `Identity`)

`sum_continuedFactor_dualFamily_of_goodDomain`: the setting is that of
`sum_continuedFactor_dualFamily`. Let `B` be irreducible and admissible, and let `D` be a nonempty
open set of parameters with the two properties of `exists_goodDomain`. Let `Q` be a compact open
subgroup of `G(F)` as in that setting and `x̌` a smooth functional on `ⁿB` fixed under the Levi
projections of the points of `P(ψ₊) ∩ Q`. Let `t` be a lower test section with value
`dualConjugateLinearEquiv x̌` on the lower test subgroup and support in its test support. Let
`(u, c, b)` be a dual family for the average over `Q ∩ K`. Let `pp` be a continued pair of the positive factor regular
at the auxiliary parameter of `x₀`, and `pm` one of the negative factor regular at the auxiliary
parameter of `x₀⁻¹`. Let `C₊` and `C₋` be their continued compact factors at `x₀` and `x₀⁻¹`.
Then for every compact-picture section `v` of `Ind_P^G(B)`

`γ⁻¹ ∑ⱼ ⟨C₊ uⱼ, δ t⟩_{K'} · ⟨C₊ v, δ (C₋ bⱼ)⟩_{K'} = ⟨C₊ v, δ t⟩_{K'}`,

where `γ = RationalDynamicSource.gammaReal (ζ') K hK`, `δ` is the identification of lower
sections and `⟨·,·⟩_{K'}` is `compactPictureDualPairing`.

## Proofs

`D` is the intersection of the preimage of the interior of `chainDomain` under
`y ↦ θ_s(y)` with the dense open set of `exists_dense_factorIrreducible`. The preimage is open
because `thetaCharacterTransport` and `Φ` are continuous. It is nonempty because both maps are
surjective. A nonempty open set meets every dense set.

`sum_continuedFactor_dualFamily_of_goodDomain` applies `sum_continuedFactor_dualFamily` on `D`.
Each hypothesis at a point `y ∈ D` is a lemma of `RationalWeakExpansionAuxiliaryGoodDomain`
applied to `θ_s(y) ∈ chainDomain`: convergence of the positive and the negative factors, and full
convergence of the four auxiliary integrals. Irreducibility is the second property of `D`.
Admissibility of the twists (`twistObject_conjugate_isAdmissible`) and invariance of `x̌`
(`mem_fixedVectors_twistObject`) hold at every parameter.
