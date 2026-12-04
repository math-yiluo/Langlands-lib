# The weighted weak constant-term identity on a dense set of orbit points

Lean module: `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionDenseIdentityProof`,
namespace `Langlands.HarishChandraSchwartz.WeakExpansion`.

This module proves `WeightedWeakExpansionDenseIdentityStatement` (module
`RationalWeakExpansionIdentityDensity`) as the theorem `weightedWeakExpansionDenseIdentity`.
The theorem has no hypotheses beyond the data of the statement.

## The statement

`WeightedWeakExpansionDenseIdentityStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hsq hRefl
hCST PG hA R PM` is the weighted form of Waldspurger's Proposition V.1.1 on a dense set of orbit
points. Its premises are:

- `I'` is proper;
- `K` is the special maximal compact subgroup;
- the normalizer lifts of the Weyl indices lie in `K`;
- the common source normalization `hN` holds.

Under these premises, take a section `q`, weighted extensions `E s` of the c-functions and lower
sections `Ψ s` with `IsWeightedCSection … (E s) q (Ψ s)` for every Weyl index `s`, and a point
`m' ∈ M'(F)`. Then the identity

`µ^G(ω) (f_ω)^w_{P'}(m') = Σ_s µ^{M'}(sω) (E^{M'}_{M'∩s·P} Ψ_{s, sω})(m')`

holds on a dense set of points `ω` of the unitary orbit `O`. The Markdown of
`RationalWeakExpansionIdentityDensity` describes the statement in full.

## The theorem `weightedWeakExpansionDenseIdentity`

Its type is
`WeightedWeakExpansionDenseIdentityStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hsq hRefl
hCST PG hA R PM`, with the statement's explicit arguments and independent universes `u` (the
field) and `uV` (the carrier of `π`). The section variables and the local instances (those of
`RationalWeakExpansionTargets` and the `DynamicOppositeCanonicalScalar` instances) are copied
from `RationalWeakExpansionDenseIdentityAssembly`.

Proof. The proof is a term. It applies the reduction
`weightedWeakExpansionDenseIdentity_of_inputs` (module
`RationalWeakExpansionDenseIdentityAssembly`). That theorem proves
`WeightedWeakExpansionDenseReductionStatement`: the dense identity follows from three
propositions. The term supplies the Library's proofs of these three:

1. `regularUnitaryTwistDense i ν I` (module `RationalWeakExpansionRegularTwistDensityProof`)
   proves `RegularUnitaryTwistDenseStatement`. Every nonzero smooth representation of `M_I(F)`
   with a central character has a dense set of regular unitary twists among the unitary
   unramified characters of `M_I(F)`.
2. `lowerCoefficientCompactPicture hG hi hν I I' hζ sc hs π mu hsq hRefl hCST R PM` (module
   `RationalWeakExpansionLowerCoefficientProof`) proves `LowerCoefficientCompactPictureStatement`:
   the lower orbit coefficient of a lower section at the transported twist is
   `lowerCompactCoefficient` of its lower compact picture.
3. `unweightedRegularPointIdentity hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hsq hRefl hCST PG hA R
   PM` (module `RationalWeakExpansionRegularPointIdentityProof`) proves
   `UnweightedRegularPointIdentityStatement`. This is Proposition V.1.1 unweighted, at every regular
   orbit point, on the compact pictures.

In the reduction, the weighted extensions give unweighted c-values on a dense open set of twists.
Multiplying the unweighted identity by `µ^G(ω)` and using the relation between weighted and
unweighted c-values gives the weighted identity on its image in the orbit. The Markdown of
`RationalWeakExpansionDenseIdentityAssembly` describes this argument.

The declaration raises `maxHeartbeats` to 4000000, as the reduction does, because elaborating
the three applications instantiates large statement terms. The module sets `maxRecDepth` to 8000.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après Harish-Chandra*,
J. Inst. Math. Jussieu 2 (2003), 235–333, registered as `waldspurger-2003-plancherel`, PDF SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7` (PDF page = printed page −
234).

- Proposition V.1.1 and its proof are on printed pp. 289–292 (one-based PDF pp. 55–58). The
  identity there is asserted at the `G`-regular points of `O`.
- Corollary V.2.3 (printed p. 294) relates the c-functions to the weighted c-functions
  `c̃_{P'|P}(s, ω)` by the Plancherel densities.
- The proof of Proposition VI.3.1 (printed p. 304) uses the weighted identity, which it derives
  from V.1.1 and V.2.3.

The proof above follows this derivation at the regular points: a dense set of orbit points
replaces the set of regular points.
