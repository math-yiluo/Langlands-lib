# Integral opposite-root triples for a test pinning

This module combines the maximal split torus of `TestPinning.exists_originalSplitTorus` (module
`Langlands.Endoscopy.Weighted.FacetSplitTorus`) with the integral opposite-root triples of
`exists_integral_oppositeTriple_of_integralTorus` (module
`Langlands.BruhatTits.IntegralModels.HyperspecialOppositeTriples`). Here `F` is a nonarchimedean
local field, `K = SeparableClosure F`, `C : LocalLevi π ρ S` is a local Levi datum (module
`Langlands.Endoscopy.Weighted.LocalLieFamily`) with integral model `C.B` of `C.G`, and
`a : TestPinning C` is a test pinning (module `Langlands.Endoscopy.Weighted.FacetHyperspecial`).

## `TestPinning.exists_integralOppositeTriples`

Assume `C.Integral`, and let `e : (a.data P).Expansion w` be an expansion at the origin. Then
there are a commutative group `T/F` with `IsAffineHom T.toGrp.X.hom` and `iT : T → C.G` such
that:

1. `iT` is a maximal split torus of `C.G`;
2. every geometric point `s` of `T` maps into the apartment of `e.chart`: there is a `b` with
   `s ≫ iT.hom.hom = e.chart.point b`;
3. for every relative root `α ∈ relativeRoots iT` there are `g ∈ rootGroupPoints iT α` with
   `g ≠ 1` and `g ∈ C.B.integralPoints`, and a pair `p` of rational points with
   `RelativeRoot.IsOppositeFactorPair iT α g p`, `p.1 ∈ C.B.integralPoints` and
   `p.2 ∈ C.B.integralPoints`.

Clauses 1 and 2 are the first two clauses of `Chart.Special` for `e.chart`. In clause 3, by
definition of `RelativeRoot.IsOppositeFactorPair`, `p.1` and `p.2` lie in the root group of `-α`
and `p.1 * g * p.2` normalizes `iT`. The theorem does not itself identify the action of this
normalizing element; the module `Langlands.GroupScheme.Rational.RootFactorPairConsequences`
shows, for instance, that it sends `α` to `-α` (`IsOppositeFactorPair.weylAction_eq_neg`).

*Proof as implemented.* `TestPinning.exists_originalSplitTorus` gives `T` and a largest split
subtorus `jQ : T → C.Q.torus` with clauses 1 and 2 for `iT = jQ ≫ C.Q.inclusion`. The
torus clause of `C.Integral` gives a relative torus `𝒯/𝒪[F]` with a closed subgroup
`j : 𝒯 → C.B.group` and an isomorphism `t` from the generic fibre of `𝒯` to `C.P.torus`, such
that the generic fibre of `j`, read through `C.B.genericIso`, is
`groupHom t.hom ≫ C.P.inclusion ≫ C.i`. Let `Dm` be the relative-component model data
`C.B.relativeComponentData_of_reductive_localField C.redG C.special`, whose neutral model is
`C.B` itself. From `C.commutes`,
`groupHom C.torus.inv ≫ C.P.inclusion ≫ C.i = C.Q.inclusion`. Hence `iT` factors through the
generic fibre of `j` as `(jQ ≫ groupHom (C.torus.inv ≫ t.inv)) ≫ Dm.neutral.genericTorusMap 𝒯 j`.
The torus `iT` is split. So `exists_integralTorusData_of_relativeTorus` makes `iT` the generic
fibre of a closed split integral torus of `C.B`. Since `C.special` says that the special fibre of
`C.B` is connected reductive, `exists_integral_oppositeTriple_of_integralTorus` gives clause 3.
Integral points of `Dm.neutral` are by definition those of `C.B`.

## Provenance

This module adds no definitions. Its theorem is derived from the Library results named above.
