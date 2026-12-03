# The hypotheses of the auxiliary dual identity at the points of the chain domain

The theorem `sum_continuedFactor_dualFamily` (module
`RationalWeakExpansionAuxiliaryContinuedIdentity`) proves the dual identity for the continued
compact c-factors from hypotheses that must hold at every parameter `y` of a nonempty open set
`D` of unramified characters of `M_I(F)`. This module proves those hypotheses pointwise:

- the two irreducibility hypotheses hold on a dense open set of parameters, for `B` irreducible
  and square integrable modulo `C_M`;
- the convergence hypotheses hold at every `y` such that `θ_s(y)` lies in the convergence domain
  `chainDomain` (module `RationalWeakExpansionChainDomain`) of the four standard integrals of the
  test-vector chain, for the conjugates of `B` and of `B^∨` to the Levi of `θ_s`;
- the admissibility and invariance hypotheses hold at every parameter.

Here `Φ` reads the scheme character `y` on `M_I(F)`, and `θ_s(y)` denotes
`thetaCharacterTransport (Φ y)`. Its character on `(s·M)(F) = Z_G(θ_s)(F)` is
`m ↦ (Φ y)(n⁻¹ m n)`.

The module `RationalWeakExpansionAuxiliaryGoodIdentity` combines these lemmas into a nonempty
open set `D` and applies `sum_continuedFactor_dualFamily`.

## Source

Waldspurger, *La formule de Plancherel pour les groupes p-adiques d'après Harish-Chandra*
(2003), `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`. One-based PDF page =
printed page − 234.

- V.1, printed pp. 288–289: the parabolics `P_s = (M' ∩ s·P)U'` and `P̃_s = (M' ∩ s·P)Ū'`, the
  representation `sω` of `s·M`, and the definition of `c_{P'|P}(s, ω)` through intertwining
  integrals.
- V.1.1 (4), printed pp. 291–292: the constants of the weak expansion at regular points.
- Théorème IV.1.1, printed p. 278: the intertwining integrals converge on a cone of unramified
  parameters, and the operators they define are rational.
- IV.3, printed p. 285, gives the generic irreducibility locus. V.3.1, printed p. 295,
  gives the normalized common-Levi comparison.

The Library obtains the irreducibility hypotheses from `genericComparisonDataOfSquareIntegrable`.
The pointwise hypotheses are inputs to `sum_continuedFactor_dualFamily` in the proof of the
factor-regular constants.

## Notation

`ψ₊` and `ψ₋` are the auxiliary cocharacters of `θ_s` and of `ζ'` and `-ζ'`; their parabolics are
`P_s` and `P̃_s` and their Levi subgroup is that of `θ_s`. `ⁿB` is the conjugate of `B` to the
Levi of `ψ₊` (`conjugateRep`), and `par₊ y`, `par₋ y` are the auxiliary parameters of `y` on the
Levis of `ψ₊` and `ψ₋` (`rationalUnramifiedCharacterTransport` along the inverse of
`factorParameterIso`).

## Contents

### Irreducibility on a dense open set (section `FactorIrreducible`)

For a cocharacter `α` with centralizer `M'` and auxiliary cocharacter `ψ_α`, with
`factorGenericData` the generic comparison datum of `ⁿB` between the parabolics of `θ_s` and
`ψ_α` (module `RationalWeakExpansionAuxiliaryGoodSet`):

- `factorGenericData_irreducible`: on the generic locus of this datum, the normalized inductions
  of the twist of `ⁿB` from the parabolic of `θ_s` and from that of `ψ_α` are both irreducible.
- `factorParameterHomeomorph_apply`: the parameter homeomorphism
  `rationalUnramifiedParameterHomeomorph` agrees with `rationalUnramifiedCharacterTransport`.
- `exists_dense_factorGeneric`: a dense open set of parameters `y` has its auxiliary parameter in
  the generic locus. It is the preimage of the dense open part of the generic locus given by
  `HasDenseGenericLocus`.
- `exists_dense_factorIrreducible`: for `B` irreducible and square integrable modulo `C_M`, both
  normalized inductions of the twist of `ⁿB` by the auxiliary parameter of `y` are irreducible for
  every `y` in a dense open set.

### The theta parameters (section `ThetaParameter`)

- `thetaParameter_apply_eq`: the character of `θ_s(y)` on the Levi of `θ_s` and the character of
  the auxiliary parameter of `y` on the Levi of `ψ_α` agree at common points. Both are
  `m ↦ (Φ y)(n⁻¹ m n)`.
- `thetaParameter_inv_apply_eq`: the same for the inverse characters.

### The hypotheses at the points of the chain domain (section `Good`)

Let `y` be a parameter with `θ_s(y) ∈ chainDomain` (hypothesis `hc`). Then:

- `mem_cDomain_of_mem_chainDomain`: the character `Φ y` on `M_I(F)` corresponding to `y` lies in
  the joint convergence domain `cDomain` of the c-family by the first two conditions of
  `chainDomain`.
- `mem_cFactorConvergenceRegion_of_mem_chainDomain`: the positive factor converges at `y`.
- `inv_mem_cFactorConvergenceRegion_of_mem_chainDomain`: the negative factor of `B^∨` converges
  at `y⁻¹`.
- `par_mem_pairFullDomainRegion_of_mem_chainDomain`: the integral from `P(θ_s)` to `P_s` on `ⁿB`
  converges fully at `par₊ y`.
- `smoothDualPullbackEquiv_thetaConjugate_apply`: the identity on functionals
  (`smoothDualPullbackEquiv`) intertwines the conjugate of `B^∨` on the Levi of `θ_s` with the
  smooth dual of `ⁿB` on the Levi of `ψ₊`.
- `inv_par_mem_pairFullDomainRegion_of_mem_chainDomain`: the integral from `P_s` to `P(θ_s)` on
  the smooth dual of `ⁿB` converges fully at `(par₊ y)⁻¹`. This is the third condition of
  `chainDomain`, moved from base `θ_s` to base `ψ₊`.
- `negativePar_mem_pairFullDomainRegion_of_mem_chainDomain`: the integral from `P_s` to `P(θ_s)`
  on `ⁿ(B^∨)` converges fully at `par₋ y⁻¹`, in base `ψ₋`.
- `inv_par_mem_pairFullDomainRegion_neg_of_mem_chainDomain`: the integral from `P_s` to `P̃_s` on
  the smooth dual of `ⁿB` converges fully at `(par₊ y)⁻¹`. This is the fourth condition of
  `chainDomain`, moved from base `θ_s` to base `ψ₊`.
- `negativePar_mem_pairFullDomainRegion_neg_of_mem_chainDomain`: the integral from `P_s` to
  `P̃_s` on `ⁿ(B^∨)` converges fully at `par₋ y⁻¹`, in base `ψ₋`.

At every parameter `y`:

- `twistObject_conjugate_isAdmissible`: if `B` is admissible, the twist of `ⁿB` by `par₊ y` is
  admissible.
- `mem_fixedVectors_twistObject` takes a compact open subgroup `Q` of `G(F)` and a
  functional in the smooth dual of `ⁿB` fixed by `P_s ∩ Q` under the action through the
  Levi projection. The same functional is fixed by `P_s ∩ Q` for the normalized inflated
  action of the smooth dual twisted by the inverse auxiliary parameter `(par₊ y)⁻¹`.

## Proofs

`exists_dense_factorGeneric` takes the dense open subset of the generic locus from the
`hasDense` field of `factorGenericData` and pulls it back along the parameter homeomorphism.
Openness is preserved by continuity and density by openness of the homeomorphism.
`exists_dense_factorIrreducible` then applies the `irreducible` field.

Write `θL = thetaLeviConjugation` for the map `M_I(F) → Z_G(θ_s)(F)` given by
`m ↦ n m n⁻¹`. By `parameterTransport_thetaCharacterTransport`, the point character of
`θ_s(y)` is `(Φ y) ∘ θL⁻¹`. The formula `factorParameterTransport_apply` evaluates the
auxiliary character using the same inverse conjugation on common points
(`thetaLeviConjugation_symm_apply_coe`, `conjugationEquiv_apply`).

The convergence lemmas use the following.

- `mem_cDomain_of_mem_pairFullDomainRegion` turns the first two conditions of `chainDomain` into
  membership of `Φ y` in `cDomain`.
- The positive factor's convergence region is the preimage of a full-domain region under the
  auxiliary parameter (`cFactorConvergenceRegion_eq`).
- The negative factor converges at `y⁻¹` by `cFactorDualConvergence`.
- The third and fourth conditions of `chainDomain` live on the Levi of `θ_s`, which equals the
  Levi of `ψ₊`. The lemma `mem_pairFullDomainRegion_of_base_eq` (module
  `RationalWeakExpansionFactorBaseChange`) moves them to base `ψ₊`. It is applied with the
  bijective intertwiner `smoothDualPullbackEquiv` and with the parameter comparison
  `thetaParameter_inv_apply_eq`.
- The same lemma, applied to `dualConjugateLinearEquiv` and `dualFactor_parameterTransport_eq`,
  moves them on to base `ψ₋` (`dualFactor_mem_pairFullDomainRegion` for the third condition).

Admissibility of the twist follows from `SmoothRep.isAdmissible_twist_iff` and
`isAdmissible_comp_continuousMulEquiv`. For the functional, `mem_fixedVectors_twist` (module
`DynamicOppositeUniformNonvanishing`) uses compactness of `Q`. The half-modulus and the
unramified twist character are trivial on the Levi projection of `P_s ∩ Q`.
