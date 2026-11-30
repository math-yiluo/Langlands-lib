# Section bounds on affinoid probes after scalar extension

Let \(K\to L\) be an isometric embedding of complete ultrametric fields,
and let a topological group act on \(L\) through isometric \(K\)-automorphisms
with continuous scalar orbits. For each saturated chart of the extended
atlas, the stored algebra presents a full domain in an extended original
chart. A finite rational cover and its pairwise intersections give an open
subgroup on which the descended bounded section operators are defined.

`saturatedChartProbe_image_coefficientLift` shows that this subgroup
preserves the image of the normalized affinoid probe. On the spectrum of
the stored domain algebra, pulling seminorms back by the descended
operator for the inverse element agrees with the ambient action on
points. Applying this to both a subgroup element and its inverse gives
equality of the probe images.

`eventually_saturatedChartSectionMap_inv` applies continuity of inversion
on that subgroup to the spectral estimate on the stored algebra. The
inverse appears because the analytic action is a left action and sections
pull back contravariantly.

`isContinuousSemilinearAction_of_saturatedChartPullbacks` takes a restriction
square for each normalized probe and the identification of its bounded
pullback with the descended operator. By `exists_iso_saturatedChartProbe`,
every `SemilinearAffinoidProbe` of the extended space is isomorphic over
the ambient space to one of the normalized probes. Lifting the isomorphism
to the actual presentations transports its test section by a bounded
pullback. The spectral estimate on that section and the openness of the
subgroup yield the original affinoid-probe test.

`isContinuousSemilinearAction_coefficientAnalyticAction` constructs these
restrictions from the invariance of the probe images. In the resulting
square, the ambient lift is the localized coefficient tower map. Lifting
the square to compatible atlas maps identifies the pullback of the
original parent-chart sections. The greatest-chart pullback after the
coefficient embedding also gives the scalar action. These equalities
determine the bounded map on the domain algebra by its universal property
and identify it with the descended rational-cover operator.

## Source and scope

Berkovich's *Étale equivariant sheaves on p-adic analytic spaces*
(unfinished 1995–1996 manuscript), §1.1, printed and PDF pp. 1–2, gives the
automorphism group of a Hausdorff analytic space the topology defined by
the subgroups of automorphisms that preserve each of finitely many compact
analytic domains and move finitely many analytic functions on them by at
most prescribed spectral bounds. An action of a topological group is
continuous when its homomorphism to this group is continuous.
Example 1.1.1(i), p. 2, states that the Galois group of the separable
closure acts continuously on the scalar extension of a \(k\)-analytic
space to the completed algebraic closure.

The conclusion here is `IsContinuousSemilinearAction`, which tests one
section at a time on the probes of the structure `SemilinearAffinoidProbe`.
The saturated image of such a probe is a chart of the saturation, that is,
a full affinoid domain of a single chart of the extended original atlas.
Compact analytic domains that are not represented by such a probe are not
tested, and no Hausdorff hypothesis on the space is used. The hypotheses
are those stated above: an isometric embedding \(K\to L\), a topological
group acting on \(L\) by isometric \(K\)-automorphisms, and continuity of
every orbit map \(g\mapsto g\cdot t\) for \(t\in L\). The Galois case of
the example is the instance where \(L\) is the completed algebraic closure;
that specialization is not made in this module.

Ground-field extension of analytic spaces and morphisms between spaces
over different fields are those of Berkovich, *Étale cohomology for
non-Archimedean analytic spaces*, Publ. Math. IHÉS 78 (1993), §1.4, printed
p. 30 (PDF p. 27): a morphism from a space over \(L\) to a space over \(K\)
is an isometric embedding \(K\to L\) with a morphism of \(L\)-analytic
spaces to the scalar extension. The source does not state the two
comparisons used in the proof. The identification of the extension along a
composite embedding \(K\to L\to M\) with the iterated extension, and the
identity expressing the restricted pullback of the lift of a coefficient
automorphism through the inverse coefficient map on scalars and through the
original sections on a parent chart, are derived in the Lean development.
Literature ID `berkovich-1993-etale-cohomology`, SHA-256
`06b42aca1c8f237e607d2cf1f15a41fdc9718324a4dc9fd5bce66574254bb91c`.

The registered folder of the manuscript is `provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`,
SHA-256 `e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`.
The PDF member has SHA-256
`91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`.
