# The weak Jacquet decompositions at a regular point of the weak expansion

This module states assertion (1) of the proof of Proposition V.1.1 in J.-L. Waldspurger,
*La formule de Plancherel pour les groupes p-adiques, d'après Harish-Chandra*, J. Inst. Math.
Jussieu 2 (2003), printed pp. 289–290, together with the formula for the lower coefficients that
the definition of `c_{P'|P}(s, ω)` gives (printed p. 289). It also records that the standard
Levi `M'(F)` is weakly locally compact.

## Setting

The statement uses the setting of `UnweightedRegularPointIdentityStatement`. Here `π` is an
irreducible admissible representation of the standard Levi `M(F)`, square integrable modulo
the split centre for the Haar measure `mu` on the quotient. The outer standard parabolic
`P' = M'U'` is proper (some simple root lies outside `I'`). `K` is the special vertex compact,
the Weyl representatives lie in `K`, and the lower density packages `PM s` satisfy the common
source normalization. The twist `χ` lies in `regularUnitaryTwists`, and for each Weyl index `s`,
`C s : CExtensionAt …` is a rational extension of `c_{P'|P}(s, ·)` regular at `χ`.

Given a compact-open normal basis adapted to the split component `A` and admissibility of the
induced representation `I_P^G(π ⊗ χ)`, `D` is `standardCasselmanPairingData`. Its `D.Nbar` is
the radical of `P'`, and `D.N` is the opposite radical. `Jord` is the normalized action of
`M'(F)` on the `D.Nbar`-coinvariants of the induced representation, and `Jopp` is the
normalized action on the `D.N`-coinvariants of its smooth dual. Both are twisted by
`standardRadicalModulus`. Their unitary parts `unitaryWeightPart j hj …` are taken along the
split component `j = standardComponentHom hA`. The `unitaryWeightProjection`s map the Jacquet
class of a vector `v` and of a smooth dual vector `ℓ` to these unitary parts; write `v̄` and `ℓ̄`
for the results. `γ(G|M')` is the real constant `RationalDynamicSource.gammaReal` of the
cocharacter of `P'` and `K`.

## `standardLeviPoints_weaklyLocallyCompact`

`M'(F)` is weakly locally compact. It is closed in the locally compact group `G(F)`
(`isClosed_standardLeviPoints`), hence locally compact.

## `WeakJacquetRegularDecompositionStatement`

The statement asserts that there are spaces `W s` and representations `τ_s` of `M'(F)` on them,
one for each Weyl index `s`, which are admissible, irreducible and pairwise inequivalent. There
are also two `M'(F)`-equivalences:

- `e`, from the unitary part of `Jord` to the product representation of the `τ_s`;
- `eDual`, from the unitary part of `Jopp` to the product representation of the smooth
  contragredients of the `τ_s`.

For every `v`, every smooth dual vector `ℓ`, every `m' ∈ M'(F)` and every `s`, they satisfy

`⟨eDual(ℓ̄)_s, τ_s(m') e(v̄)_s⟩ = γ(G|M') · L_s(v ⊗ ℓ)(m')`,

with `L_s(v ⊗ ℓ)(m')` equal to
`lowerCompactCoefficient … (PM s) χ ((C s).value ((compactTensor χ).symm (v ⊗ ℓ))) m'`. This is
the coefficient `E^{M'}_{M'∩s·P}` of the value of `c_{P'|P}(s, ω)` on the compact picture of
`v ⊗ ℓ`, at `ω = π ⊗ χ`, evaluated at `m'`.

### Origin in the source

In Waldspurger's proof, `τ_s` is `I^{M'}_{M'∩s·P} sω`. The equivalences `e` and `eDual` are
induced by the maps `α` and `α̌`, given by

`v_s(m') = δ_{P'}(m')^{-1/2} (J_{P_s|s·P}(sω) λ(s) v)(m')`

and its dual analogue with `δ_{P̄'}` and `J̃_{P_s|s·P}(sω̌)`. Assertion (1) says that `α` and `α̌`
factor through the weak Jacquet modules and define `M'`-equivariant isomorphisms there.
Waldspurger proves it from Propositions IV.2.2 and III.4.1 and Lemma III.3.3. The
representations `I^{M'}_{M'∩s·P} sω` are irreducible and pairwise non-isomorphic, and each
component map is nonzero.

The coefficient identity is the equality `ϕ_s(m') = γ(G|M')^{-1} ⟨π_s(m') v_s, v̌_s⟩` of p. 290.
It follows from the definition on p. 289,

`c_{P'|P}(s, ω)(v ⊗ v̌) = γ(G|M')^{-1} [J_{P_s|s·P}(sω) λ(s) v ⊗ J̃_{P_s|s·P}(sω̌) λ(s) v̌]`.

The operator `c_{P'|P}(s, ω)` is rational in `ω` and regular at the `G`-regular points; at
`χ` its value on the compact pictures is `(C s).value`, which does not depend on the extension
(`CExtensionAt.value_eq`).

The statement keeps only the properties of `τ_s`, `e` and `eDual` that the remaining steps
use. It does not name the particular representations of the source. In the source, the
factor `γ(G|M')` sits in the definition of `c_{P'|P}(s, ω)`; here it appears on the right
side.

This file states the decomposition and does not prove it.
