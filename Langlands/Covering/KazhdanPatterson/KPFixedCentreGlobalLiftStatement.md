# The finite-place global lift for a fixed character of the covered centre

`Langlands.KazhdanPatterson.KPFixedCentreGlobalLiftStatement` states a finite-place form
of the Theorem of §28 of Flicker and Kazhdan. It fixes a character of the **whole**
covered centre throughout existence and uniqueness. This module states the result and
defines its character conditions. It contains no proof of the correspondence.

## Why the central character matters

Flicker and Kazhdan fix the central character at the outset (p. 53) and use the
corresponding discrete spectrum in §18 (p. 81) and §28. In the Library,
`IsKPDiscreteAutomorphicRepresentation ν hν ε V` specifies only the character of the
coefficient group among the central character data. The quotient itself also imposes
triviality on central elements in the subgroup by which one divides. The proposition
[`KPGlobalLiftStatement`](KPGlobalLiftStatement.md) quantifies over that larger spectrum.
Its unrestricted uniqueness assertion goes beyond the fixed-character convention of §28.

This distinction persists when the local lifting relation is written as Zou's (3.2).
Remark 3.1 allows that identity to be tested without first prescribing the entire central
character. The bijection of Proposition 3.6 uses a fixed character. For instance, a character
of the ordinary local group of exponent dividing `n` is invisible on the projections of
star lifts, which are `n`-th powers. A global twist of this form at every finite place can
therefore preserve every finite-place test. If it is unitary, continuous, trivial on the
automorphic subgroup and the coefficient group, locally of open kernel on the ordinary
groups, and nontrivial on some covered central element, twisting changes the central action.
This observation is conditional on such data. It supplies no arithmetic example. Prescribing
one character for the whole theorem excludes precisely this change of central action.

## The two characters

Write `D` for the adelic cocycle data, `G̃` for `D.cocycle.Extension`, `σ` for the rational
lift and `H = kpAutomorphicSubgroup D σ`. The automorphic quotient is `H \ G̃`. The ordinary
character `ω` is a continuous homomorphism from the idele class group to `ℂˣ`. The premise
`S.HasCentralCharacter ω` imposes this character on the actual automorphic forms in `S`.
Thus for an idele `z`, scalar translation multiplies their values by
`centralIdeleCharacter K ω z`, as expressed by `centralCharacter_evaluate` in
`Langlands.Automorphic.OperatorRealization`. The split-centre invariance of `S` is retained.

`IsKPCompatibleCentralCharacter` requires unit modulus for `ω` and the following conditions
on a homomorphism `Ω` from `Subgroup.center G̃` to `ℂˣ`.

* It is continuous in the subspace topology for `D.adelicTopology` and has unit modulus.
* On the central injection of `μ_n(K)` it is exactly the given faithful `ε`.
* It is trivial on `Z(G̃) ∩ H`. For an element of this intersection, centrality makes right
  translation on the quotient the identity.
* At **each** place `v`, including the infinite places, and for every `a ∈ K_vˣ`, the element
  `kpScalarPowerAtPlace … v a` belongs to `Z(G̃)` and satisfies
  \[
      \Omega\bigl(\iota_v(s_v(a^n I_r))\bigr)
         = \omega([j_v(a)]).
  \]
  Here `j_v = kpPlaceIdeleInclusion`, and brackets denote the idele class. On the left,
  `scalarPowerLift` takes the normalized cocycle section **at** the scalar matrix `aⁿ I`.
  This distinguishes the section from the `n`-th power of a chosen lift of `a I`.
  At a finite place `ι_v` is `kpFinitePlaceTwistedAdelicEmbedding`, so this uses the same
  twisted cocycle as `IsKPFinitePlaceLocalLift`. At an infinite place the section is in
  `kpNumberFieldLocalBruhatCocycle` coordinates. The inverse of
  `kpNumberFieldLocalBruhatEquiv` takes it to the local factor before `D.localEmbedding`.
  The existential witness of centrality is required for every argument of the formula.

The formula implements the local central character relation of p. 54. Substituting `a`
with `aⁿ = 1` gives the same left side as at `1`, so the local ordinary character is trivial
on `μ_n(K_v)`. All the character conditions can be tested before choosing a covered
automorphic representation. No existence of an extension of `ε` is asserted.

`HasKPCentralAction ν hν Ω V` says that for every central `z` and every `x ∈ V`,
`kpL2RightAction ν hν z.val x = (Ω z : ℂ) • x`. The character here is for right translation
on the representation space. The inverse character that can arise in test functions would
give a different condition.

## Scope and conclusion

The cover, local topologies, completion identifications, measure and ordinary representation
have exactly the hypotheses described in [the unrestricted statement](KPGlobalLiftStatement.md#the-statement).
In particular the number field contains the `n`-th roots of unity, `r = r' + 1 ≥ 2`,
the determinant twist is `c`, and `ν` is a nonzero finite right invariant measure. The
cuspidal realization `S` is spherical at infinity and metic at every finite place. At three
distinct finite places `u i` the components are irreducible and essentially square-integrable,
with the one at `u 0` supercuspidal. The last condition allows the simple trace formula
with a supercusp form in §18, avoiding the additional Assertion in §28. The sphericity
hypothesis restricts the infinite components, where the source also has a metic condition.

For **each** pair `ω, Ω` satisfying the preceding premises there is a genuine discrete
subspace `V` of `L²(ν)` with central action `Ω` and `IsKPFinitePlaceGlobalLift … S V` at
every finite place. Every genuine discrete subspace `V'` with this **same** central action,
lifting to `S` at all but finitely many finite places and satisfying
`IsKPFinitePlaceEllipticComponent` at `u 0` and `u 1`, equals `V` as a subspace. This equality
includes multiplicity one. The elliptic condition requires a lift to an essentially
square-integrable ordinary representation. All the local predicates, including the character
identity, are imported unchanged. No lifting conclusion at infinity is included.

A spectral comparison used to deduce this equality must account for the competing subspaces
and their multiplicities within the prescribed character. A sum over some family of genuine
representations does not by itself provide that information.

## Sources

* Y. Z. Flicker and D. A. Kazhdan, [Metaplectic correspondence](https://doi.org/10.1007/BF02699192),
  Publ. Math. IHÉS 64 (1986), pp. 53–54, §§18–20, §26, §27.3 and §28 (pp. 104–106).
  The prescribed central character and power relation come from the introduction. The
  finite-place formulation and quotient conventions are the specializations explained above.
* Y. Z. Flicker, [On the symmetric square. Unit elements](https://doi.org/10.2140/pjm.1996.175.507),
  Pacific J. Math. 175 (1996), Appendix, pp. 520–522, for the extension of unit transfer
  beyond the coprimality restriction in the earlier paper.
* J. Zou, [Local metaplectic correspondence and applications](https://doi.org/10.1007/s00209-023-03368-6),
  Math. Z. 305 (2023), article 43, §3.1, (3.2), Remark 3.1 and Proposition 3.6, for the local
  character convention and the scope of the bijection.
