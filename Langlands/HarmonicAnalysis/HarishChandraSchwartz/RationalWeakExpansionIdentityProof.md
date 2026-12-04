# The weighted weak constant-term identity at every orbit point

Lean module: `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionIdentityProof`,
namespace `Langlands.HarishChandraSchwartz.WeakExpansion`.

This module proves `WeightedWeakExpansionIdentityStatement` (module
`RationalWeakExpansionIdentityInputs`) as the theorem `weightedWeakExpansionIdentity`. The theorem
has no hypotheses beyond the data of the statement. Its axioms are `propext`, `Classical.choice`
and `Quot.sound`. [Statement](RationalWeakExpansionIdentityInputs.md)

## The statement

`WeightedWeakExpansionIdentityStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hsq hRefl hCST PG
hA R PM` is the identity used in Waldspurger's proof of Proposition VI.3.1, the weighted form of
Proposition V.1.1. Here `π` is an irreducible admissible representation of `M_I(F)` that is square
integrable modulo `C_M = A_M(F)` (argument `hsq`), `PG` is the upper density package, `R` is a
system of representatives of `W(M'|G|M)` and `PM s` are the lower density packages. The premises
are:

- `I'` is proper;
- `K` is the special maximal compact subgroup (`IsSpecialVertexCompact ν hi K`);
- the normalizer lifts of the Weyl indices lie in `K` (`LiftsInCompact R`);
- the common source normalization `hN` holds.

Under these premises, take a section `q ∈ C^∞(O, P)`, weighted extensions `E s` of the
c-functions and lower sections `Ψ s` with `IsWeightedCSection … (E s) q (Ψ s)` for every Weyl
index `s`. Then for **every** point `ω` of the unitary orbit `O` and every `m' ∈ M'(F)`,

`µ^G(ω) (f_ω)^w_{P'}(m') = Σ_s µ^{M'}(sω) (E^{M'}_{M'∩s·P} Ψ_{s, sω})(m')`.

The Markdown of `RationalWeakExpansionIdentityInputs` describes the statement in full.

## The theorem `weightedWeakExpansionIdentity`

Its type is
`WeightedWeakExpansionIdentityStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hsq hRefl hCST PG
hA R PM`, with the statement's explicit arguments and independent universes `u` (the field) and
`uV` (the carrier of `π`). The section variables and the local instances (those of
`RationalWeakExpansionTargets` and the `DynamicOppositeCanonicalScalar` instances) are copied from
`RationalWeakExpansionIdentityDensity`.

Proof. The proof is a term. It applies the reduction `weightedWeakExpansionIdentity_of_dense`
(module `RationalWeakExpansionIdentityDensity`). That theorem derives
`WeightedWeakExpansionIdentityStatement` from two propositions for the same data. The term supplies
the Library's proofs of these two:

1. `rationalOrbitWeakTermContinuity hG hi hν I I' hKc hPK π CM hCM mu hsq hA` (module
   `RationalOrbitWeakTermContinuityProof`) proves `RationalOrbitWeakTermContinuityStatement` for
   `J = I'` and the central subgroup `C = C_M = rationalLeviSplitCenter I sc`. For every section
   and every point of `M'(F)` the weak constant term `ω ↦ (f_ω)^w_{P'}(m')` is continuous on `O`.
2. `weightedWeakExpansionDenseIdentity hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hsq hRefl hCST PG
   hA R PM` (module `RationalWeakExpansionDenseIdentityProof`) proves
   `WeightedWeakExpansionDenseIdentityStatement`. Under the same premises and for the same `q`,
   `E`, `Ψ` and `m'`, the identity holds on a dense set of points of `O`.

In the reduction both sides of the identity are continuous functions of `ω` on `O`. The left side
is continuous by continuity of `µ^G` (`continuous_standardLeviPlancherelWeight`) and by the
continuity input. The right side is continuous because the lower weights, the lower coefficients and
the lower orbit map are continuous. Two continuous functions that agree on a dense set agree
everywhere. The Markdown of `RationalWeakExpansionIdentityDensity` describes this argument.

The module sets `maxRecDepth` to 8000, as the reduction module does.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après Harish-Chandra*,
J. Inst. Math. Jussieu 2 (2003), 235–333, registered as `waldspurger-2003-plancherel`, PDF SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7` (PDF page = printed page −
234).

- Proposition V.1.1 and its proof are on printed pp. 289–292. The identity there is asserted at
  the `G`-regular points of `O`.
- Corollary V.2.3 (printed p. 294) relates the c-functions to the weighted c-functions
  `c̃_{P'|P}(s, ω)` by the Plancherel densities.
- The proof of Proposition VI.3.1 (printed p. 304) asserts the weighted identity for every
  `χ ∈ Im X(M)`, deriving it from V.1.1 and V.2.3.

The source does not spell out the passage from the `G`-regular points to all of `O`. The proof
above makes it by continuity, from the identity on a dense set of orbit points.
