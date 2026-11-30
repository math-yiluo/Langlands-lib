# Actual common-Levi rational continuation existence: proof

Lean module: `Langlands.Representation.Plancherel.DynamicCommonLeviContinuationProof`,
namespace `Langlands.Plancherel.DynamicCommonLeviContinuation`.

`Langlands.Plancherel.DynamicCommonLeviContinuation.conditionalDynamicCommonLeviContinuation`
proves exactly the proposition
`Langlands.Plancherel.DynamicCommonLeviContinuation.ConditionalDynamicCommonLeviContinuationStatement.{u, uV}`
of the module `Langlands.Representation.Plancherel.DynamicCommonLeviContinuationStatement`,
at independent universes `u` (the field) and `uV` (the inducing carrier).
[Statement](DynamicCommonLeviContinuationStatement.md)

The statement is the common-Levi existence consequence of J.-L. Waldspurger,
*La formule de Plancherel pour les groupes p-adiques (d'après Harish-Chandra)*,
J. Inst. Math. Jussieu 2 (2003), 235–333, Théorème IV.1.1 (printed p.278 /
PDF p.44), with the integral, compact-picture and rationality conventions of IV.1
(printed pp.276–278 / PDF pp.42–44). The source is registered as
`waldspurger-2003-plancherel`. The paper does not state this Lean form; it is
derived from IV.1.1 for two dynamic parabolics with one common Levi.

## Scope

The theorem has no hypotheses beyond the binders of the statement. Its data are:

- an arbitrary nonarchimedean local field `F : Type u`, of any characteristic;
- an affine, locally finite type, connected reductive group scheme `G` over
  `Spec F`, with no splitness, quasisplitness or positive-rank condition;
- cocharacters `χ`, `ψ`, `ψ'` with
  `Dynamic.centralizer ψ = Dynamic.centralizer χ` and
  `Dynamic.centralizer ψ' = Dynamic.centralizer χ`;
- a compact open subgroup `K` of `G(F)` with the two factorizations
  `G(F) = P(ψ)(F) K` and `G(F) = P(ψ')(F) K`;
- an admissible finite-length representation `A : SmoothRep.{0, u, uV} ℂ (levi χ)`
  of the literal common dynamic Levi.

For these data the theorem gives `CommonLeviContinuationExists χ hG K hK ψ hψ hψK ψ' hψ' hψ'K A`:

- the squared-modulus identity `SquaredModulusCompatibility` for the two common
  decompositions;
- a nonempty open set `Ω` in `unramifiedCharacters (normCharacters χ)`, the
  unramified characters built from all rational-character norms of
  `parameterScheme χ`, contained in `pairFullDomainRegion χ K hK ψ hψ ψ' A`;
- `IsRationalOperatorOn Ω` for the exact `restrictedCompactFamily` on `Ω`;
- `Nonempty (PairContinuation …)` for the same family.

No irreducibility, finite-dimensionality or other analytic premise is assumed. The
axioms of the theorem are `propext`, `Classical.choice` and `Quot.sound`.

## Proof

The Lean term is one application:

```
conditionalDynamicCommonLeviContinuation_of_presentationReduction.{u, uV, 0}
  DynamicCommonLeviPresentationReduction.dynamicCommonLeviPresentationReduction
  conditionalParabolicIntertwining
```

Its three declaration-level dependencies are:

- `Langlands.Plancherel.DynamicCommonLeviContinuation.conditionalDynamicCommonLeviContinuation_of_presentationReduction`
  (module `Langlands.Representation.Plancherel.DynamicCommonLeviContinuationAssembly`):
  `DynamicCommonLeviPresentationReductionStatement.{u, uV, uW}` and
  `ConditionalParabolicIntertwiningStatement.{u, uV, uW}` together imply
  `ConditionalDynamicCommonLeviContinuationStatement.{u, uV}`.
  [Assembly](DynamicCommonLeviContinuationAssembly.md)
- `Langlands.Plancherel.DynamicCommonLeviPresentationReduction.dynamicCommonLeviPresentationReduction`
  (module `Langlands.Representation.Plancherel.DynamicCommonLeviPresentationReduction`)
  proves `DynamicCommonLeviPresentationReductionStatement.{u, uV, uW}`: from
  `ConditionalParabolicIntertwiningStatement.{u, uV, uW}`, for compatible complete
  parabolic root presentations with the displayed realizations, point
  decompositions and factorizations, the actual `CommonLeviContinuationExists`
  follows. [Proof](DynamicCommonLeviPresentationReduction.md)
- `Langlands.Plancherel.conditionalParabolicIntertwining`
  (module `Langlands.Representation.Plancherel.ConditionalParabolicIntertwiningProof`)
  proves `ConditionalParabolicIntertwiningStatement.{u, uV, uW}`, the conditional
  actual-point form of Waldspurger's Théorème IV.1.1.
  [Proof](ConditionalParabolicIntertwiningProof.md)

### Universes

The two premises of the assembly theorem carry a third universe `uW`, the carrier
universe of the equivalent representatives in the naturality square of IV.1.1.
It does not occur in `ConditionalDynamicCommonLeviContinuationStatement`. The proof
instantiates it at `0`. The field universe `u` and the inducing-carrier universe
`uV` pass through unchanged.

## How the assembly uses these theorems

`conditionalDynamicCommonLeviContinuation_of_presentationReduction` introduces
exactly the binders of the target and builds the structural data the reduction
needs:

1. `commonLeviAssemblyData` (same module) builds the simultaneous data.
   `DynamicCommonLeviPresentations.commonData` (module
   `Langlands.Representation.Plancherel.DynamicCommonLeviPresentations`) chooses one
   split component `a` of `parameterScheme χ` by `splitComponentStatement` and builds
   two complete presentations on the literal common Levi model by `parabolicData`.
   That construction uses `fixedLeviParabolicModel` and
   `Langlands.GroupScheme.parabolicRootPresentationExistence`, takes the geometric
   unipotent radicals from `dynamicGeometricUnipotentRadical`, and records the
   all-test `Realizes` witnesses. `CommonData.levi_comp` shows that the two Levi
   composites coincide. `oppositeData` gives the represented dynamic parabolic of
   the negative split-component cocharacter of the second presentation, together
   with its geometric radical.
2. `parameterScheme_locallyOfFiniteType` gives local finite type of the common Levi.
3. `commonLeviContinuationExists_of_presentations` (module
   `Langlands.Representation.Plancherel.DynamicCommonLeviPointAssembly`) builds the
   point decompositions, closedness of the parabolics and radicals, continuity of
   the Levi projections, a finite enumeration of the relative Weyl group, and the
   transported factorizations of the original `K`. It then applies the
   presentation reduction with the IV.1.1 theorem and the original `K`, `A` and
   factorization witnesses.

## Provenance

The statement is a consequence of Waldspurger's Théorème IV.1.1 in the form
described in its Markdown. This proof is an internal composition of the three
Library theorems named above. The route through the structural assembly and the
presentation reduction is described in those modules' Markdown and does not
follow the source's proof.
