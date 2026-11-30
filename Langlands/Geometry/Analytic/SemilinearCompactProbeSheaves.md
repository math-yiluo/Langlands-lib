# Quasi-étale sheaves with smooth semilinear actions

`varyingFieldQuasiEtaleTranslate` postcomposes the structural arrow to the
base by an isomorphism in `SpaceOverField`. The comparison along its inverse
keeps all domains and underlying maps of a finite compact Hausdorff covering
family. The counit of the translation equivalence gives membership of the
translated family in the original covering sieve. Thus every such translation
is cocontinuous for the compact-probe topology.

`varyingFieldTwistedQuasiEtaleTopology` uses the resulting translation
invariance to pull the covering test back to arrows over the base.
`SemilinearQuasiEtaleGSheaf` is the full subcategory of sheaves on this
twisted site satisfying the following condition. For every compact
Hausdorff test object, every admissible semilinear lift on an open subgroup
`H` of `G` and every section, some open subgroup of `G` contained in `H`
fixes the section. This is `IsDiscreteSection` for the local action system
`semilinearCompactLiftSystem`. The lifts are the ones in
`SemilinearActionLift`, tested by `IsContinuousSemilinearAction` on actual
affinoid domains. Comparing two lifts on a common open subgroup compares
their actions on sections.

The Lean definition takes a group `G` with a topology and does not assume
that `G` is a topological group. For a topological group the condition is
equivalent to openness of the stabilizer of the section in `H`, since a
subgroup containing an open subgroup is then open. Without that assumption
it is weaker. On the cyclic group of order four with open sets `∅`, `{1}`
and the whole group, the trivial subgroup is open and fixes every section,
while a stabilizer of order two is not open.

These constructions are a model of the quasi-étale case of Berkovich,
*Étale equivariant sheaves on p-adic analytic spaces*, retained `Equish_1996`
manuscript, §1.1, printed and PDF pp. 1–2, §1.2, p. 3, and Definition 1.4.1,
pp. 7–8. In §1.1 all analytic spaces are Hausdorff, `G` is a topological
group and its action on the base is continuous for the topology of the
automorphism group. The source's compactness convention includes
Hausdorffness. For a quasi-étale morphism `U → X` with compact `U`, the
action extends canonically to a continuous action of an open subgroup
`G_U` on `U`, and Definition 1.4.1 asks that the action of `G_U` on the
sections over `U` be discrete.

The Lean definition assumes neither Hausdorffness of the base nor
continuity of the homomorphism `ρ`. It is the twisted compact-probe model.
Its covering test is the one of `varyingFieldQuasiEtaleTopology` in
`GroundFieldChangingQuasiEtaleSite`, and it tests every admissible lift
in place of a canonical one. Reading it as the source's category uses the
source's ambient hypotheses, a comparison of the compact-probe covering
rule with the source's quasi-étale coverings, and the existence of lifts on
compact tests together with agreement of any two lifts on a common open
subgroup. This module proves none of these three.

Literature ID
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`,
folder SHA-256 `e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`,
PDF SHA-256 `91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`.
