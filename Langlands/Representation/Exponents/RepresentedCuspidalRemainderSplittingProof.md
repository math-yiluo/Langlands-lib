# Renard VI.3.5: the represented cuspidal/remainder splitting

The module proves the published proposition
`Langlands.Aubert.General.RepresentedParabolic.RepresentedCuspidalRemainderSplittingStatement`
(module `Langlands.Representation.Exponents.RepresentedCuspidalRemainderSplittingStatement`)
by the theorem

```lean
theorem representedCuspidalRemainderSplitting :
    RepresentedCuspidalRemainderSplittingStatement.{u, v}
```

with the field universe `u` and the representation-carrier universe `v`
independent.

The source is David Renard, *Représentations des groupes réductifs p-adiques*,
French version of 9 July 2026, VI.3.5 Theorem, printed pp.146–147 / PDF
pp.152–153, registered as
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`. The
statement is the objectwise two-summand consequence of that theorem: the
decomposition `M(G) = M(G)_sc × M(G)_ind` gives each smooth representation a
supercuspidal part and a part with no supercuspidal subquotient. The finer
decomposition of `M(G)_sc` into inertia classes and the category equivalence
are not part of the statement.

## What is proved

For every nonarchimedean local field `k` (with `T2Space k`), every connected
reductive group `G` over `k` whose rational points, with the canonical point
topology `RationalPointFamily.pointTopology`, form a locally compact
nonarchimedean group, and every smooth complex representation `A` of the
rational points, `HasCuspidalRemainderSplitting A` holds: there are smooth
representations `Y true`, `Y false` with maps `j b : Y b ⟶ A` such that

- `Y true` is `IsSupercuspidal`: its normalized Jacquet module is trivial
  (`Subsingleton`) for every proper (`¬ IsIso p`) actual rational parabolic
  `p`, every rational Levi subgroup and every matching geometric unipotent
  radical with Levi-first multiplication an isomorphism;
- no nontrivial `D` with `SmoothRep.IsSubquotient D (Y false)` is
  supercuspidal (no irreducibility, admissibility or finite-length condition on
  `D` or `A`);
- `Cofan.mk A j` is a coproduct.

## Implemented proof

The proof is one application of the Library's six-input reduction
`representedCuspidalRemainderSplitting_of_fixedLevelFiniteness` (module
`Langlands.Representation.Exponents.RepresentedCuspidalRemainderSplittingReduction`),
whose six hypotheses are all theorems of the Library:

| Hypothesis of the reduction | Theorem supplied | Module |
| --- | --- | --- |
| `CuspidalSupport.RationalNormKernelFixedLevelFinitenessStatement.{u, v}`, condition (KF) of Renard IV.1.7 on the norm kernel, as verified in the proof of VI.3.4 | `CuspidalSupport.rationalNormKernelFixedLevelFiniteness` | `Langlands.Representation.CuspidalSupport.RationalNormKernelFixedLevelFinitenessProof` |
| `GroupScheme.ParabolicDynamicStatement.{u}`, parabolic subgroups are dynamic `P(χ)` (Milne, Theorem 25.1) | `GroupScheme.parabolicDynamic` | `Langlands.GroupScheme.Absolute.ParabolicDynamicProof` |
| `GroupScheme.SmoothMaximalSplitTorusConjugacyStatement.{u}`, rational conjugacy of maximal split tori | `GroupScheme.smoothMaximalSplitTorusConjugacy` | `Langlands.GroupScheme.Rational.SmoothMaximalSplitTorusConjugacyProof` |
| `GroupScheme.StandardCocharacterStatement.{u}`, standard cocharacters and standard subgroups | `GroupScheme.standardCocharacter` | `Langlands.GroupScheme.Rational.StandardCocharacterProof` |
| `GroupScheme.RelativeRootSystemStatement.{u}`, the relative root system (Milne 25.16–25.17, Borel–Tits 5.8) | `GroupScheme.relativeRootSystem` | `Langlands.GroupScheme.Rational.RelativeRootSystemProof` |
| `BruhatTits.SpecialCompact.JointSpecialCompactBasisExistenceStatement.{u}`, Renard V.5.1–V.5.2 at one special vertex | `BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence` | `Langlands.BruhatTits.SpecialCompact.JointBasisProof` |

The reduction instantiates (KF) at its field and carrier universes `u`, `v`;
the theorem `rationalNormKernelFixedLevelFiniteness` is stated in independent
universes `uF`, `uV`, so it applies there.

Inside the reduction, the splitting follows Renard's proof of VI.3.5. A maximal
split torus and a generic cocharacter are chosen internally; (KF) gives the
finiteness of the compact-class fixed strata of the norm kernel
`Plancherel.rationalCommonNormKernel G`. The components
`CuspidalSupport.rationalNormKernelCompactComponents` are the range (`true`)
and kernel (`false`) of the norm-kernel compact projector
`CuspidalSupport.rationalNormKernelCompactProjector`, an intertwining
idempotent of `A`. Their inclusions into `A` form the coproduct certified by
`CuspidalSupport.rationalNormKernelCompactCofanIsColimit`. This is Renard's
decomposition `Res V = V_c ⊕ V_nc` for the restriction to `⁰G`, stable under
`G`. The two VI.2.1 comparisons then identify the components:
`isSupercuspidal_of_compactRestriction` shows that the range is supercuspidal
for every proper actual parabolic, and `compactRestriction_of_isSupercuspidal`
shows that a nontrivial supercuspidal subquotient of the kernel would have
compact norm-kernel restriction, which the kernel component excludes.

The theorem uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.
