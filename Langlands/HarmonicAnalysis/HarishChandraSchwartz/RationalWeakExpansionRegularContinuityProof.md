# Proof of the regular-point weak expansion from a dense open set of twists

This module proves `UnweightedRegularPointIdentityContinuityStatement` (module
`RationalWeakExpansionRegularContinuity`). Let `Q` be a predicate on unitary unramified
characters of `M(F)` that holds on an open dense set. The theorem
`unweightedRegularPointIdentityContinuity` shows that the regular-point identity of
Proposition V.1.1 at the regular twists with `Q` (`UnweightedRegularPointIdentityOnStatement`)
implies the identity at every regular twist (`UnweightedRegularPointIdentityStatement`). The
argument is by continuity in the twist; the module `RationalWeakExpansionRegularContinuity`
explains how it replaces Waldspurger's use of Proposition IV.2.2(ii).

## Generic lemmas

- `eq_of_continuousAt_of_eqOn_closure`: two functions into a Hausdorff space that are
  continuous at a point `x` of the closure of a set `S`, and agree on `S`, agree at `x`
  (uniqueness of limits along `𝓝[S] x`).
- `mem_closure_inter_inter_of_dense`: if `S` is open with `x ∈ S`, `U` is open and dense, and
  `D` is dense, then `x ∈ closure (S ∩ U ∩ D)`.
- `continuousAt_apply_sum_smul`: let `Λ x` be linear functionals that are continuous at `x₀`
  on each fixed vector. Then `x ↦ Λ x (Σ_j b_j(x) w_j)` is continuous at `x₀` when the
  coefficients `b_j` are continuous at `x₀`.
- `continuousAt_apply_operator_sum_smul`: the same for `x ↦ Λ x (N x (Σ_i a_i(x) v_i))`, when
  `N x` is a family of linear maps with, for each vector `v`, a finite expansion
  `N x v = Σ_j b_j(x) w_j` whose coefficients are continuous at `x₀`.
- `firstCountableTopology_unitaryUnramifiedCharacters`: the unitary unramified characters of
  `M_I(F)` form a first-countable space, being homeomorphic to a finite product of circles by
  `leviRationalUnitaryCoordinates`.

## Continuity of the lower coefficients

`continuous_lowerCompactCoefficient`: for a fixed lower compact picture `ψ` and a fixed
`m' ∈ M'(F)`, the map `z ↦ lowerCompactCoefficient … z ψ m'` is continuous on the unitary
unramified characters of `M_I(F)`. By definition `lowerCompactCoefficient … z` is the composite
of the coefficient map on `M'(F)` with the inverse compact-picture isomorphism at the conjugate
character `sz = lowerUnramifiedCharacterConjugation … z`, a character of the conjugated
inducing Levi `(s·M)(F)`. This group can be a proper subgroup of `M'(F)`. The lemma applies
`continuous_compactCoefficient_comp_twist` (module `CompactCoefficientTwistContinuity`) with
ambient group `M'(F)` to the family `z ↦ sz`. This family is continuous because
`lowerUnramifiedCharacterConjugation` is a homeomorphism. It is unitary because
`(sz)(u) = z(e⁻¹ u)` for `u ∈ (s·M)(F)`, where `e : M_I(F) ≃ (s·M)(F)` is the conjugation
isomorphism `lowerLeviConjugation`. The point `m' ∈ M'(F)` only serves as the point at which
the resulting coefficient is evaluated. The other inputs are first countability, the lower
package's compact subgroup and its Iwasawa decomposition (`lowerPackage_iwasawa`), the closed
lower parabolic and closed radical with their continuous Levi projection, the continuous norm
characters of `(s·M)(F)`, unimodularity of `M'(F)` (`rationalReductiveUnimodularity`), the
modular character of the lower parabolic (`parabolic_modularCharacter_eq`) and admissibility of
the twisted pullback of `π` along `e⁻¹`. The definition is unfolded and the result is matched
with `convert … using 3`.

## The main theorem

`unweightedRegularPointIdentityContinuity`. Fix `Q`, an open dense set `U` on which `Q` holds,
and the restricted identity. Fix also the premises of `UnweightedRegularPointIdentityStatement`,
a regular twist `χ₀`, extensions `C s` regular at `χ₀`, a section `q` and `m' ∈ M'(F)`.

1. The denominators `d_s` of the `C s` are continuous on the unitary characters
   (`continuous_unramifiedRegularFunction`). So `S = ⋂_s {d_s ≠ 0}` is open (the Weyl indices
   are finite, `finite_weylIndex`) and contains `χ₀`.
2. The regular twists are dense: `regularUnitaryTwistDense`, applied with the central
   character supplied by the square integrability `hsq`. Here `π` is nontrivial because it is
   irreducible. By `mem_closure_inter_inter_of_dense`, `χ₀` lies in the closure of
   `S ∩ U ∩ regularUnitaryTwists i ν I π.obj`.
3. The left side `f(χ) = rationalOrbitWeakConstantTerm … q (orbitMap χ) m'` is continuous:
   `rationalOrbitWeakTermContinuity` composed with `continuous_discreteSeriesOrbitMap`.
4. The right side is
   `g(χ) = Σ_s lowerCompactCoefficient … (PM s) χ (d_s(χ)⁻¹ • N_s(χ)(sectionCompactPicture … q χ)) m'`,
   with `N_s` the numerator of `C s`. Each summand is continuous at `χ₀`:
   - `d_s⁻¹` is continuous at `χ₀`, since `d_s(χ₀) ≠ 0`;
   - the compact picture of `q` is a finite combination `Σ_j a_j(eM χ) v_j` with smooth torus
     functions `a_j`, by `mem_finiteSmoothFamilies_iff` applied to `q.property.2`, where `eM`
     is the homeomorphism `leviRationalUnitaryCoordinates`;
   - `N_s` is polynomial (`(C s).polynomial`), so each `N_s(χ) w` is a finite combination of
     fixed vectors with regular-function coefficients;
   - the lower coefficient of each fixed vector is continuous (`continuous_lowerCompactCoefficient`).

   `continuousAt_apply_operator_sum_smul` combines these.
5. On `S ∩ U ∩ regularUnitaryTwists i ν I π.obj` the two sides agree. At such a `χ`, the
   restricted identity applies, with `Q χ` from `χ ∈ U`, to the extensions with the same
   denominators and numerators as the `C s`, now regular at `χ` because `χ ∈ S`. Their values
   are `d_s(χ)⁻¹ • N_s(χ)`.
6. At `χ₀`, `g(χ₀)` is the right side of the identity, since `(C s).value = d_s(χ₀)⁻¹ • N_s(χ₀)`.
   `eq_of_continuousAt_of_eqOn_closure` gives `f(χ₀) = g(χ₀)`.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après Harish-Chandra*,
J. Inst. Math. Jussieu 2 (2003), 235–333, registered as `waldspurger-2003-plancherel`, PDF SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7` (PDF page = printed page −
234): Proposition V.1.1 and its proof, printed pp. 289–292. The continuity argument of this
module is not in the source; it replaces the use of Proposition IV.2.2(ii), printed p. 284.
