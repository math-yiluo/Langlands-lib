# Greatest-chart pullbacks for semilinear affinoid probes

Let \(U\) be a presented affinoid probe with a greatest chart, and let \(a\)
be an endomorphism of \(U\) in the varying-field analytic category. Its
analytic component maps \(U\) into its scalar extension along the induced
field embedding. Scalar extension preserves the containments of chart
ranges, so the same chart index is greatest in the target.

`SemilinearAffinoidProbe.strongRepresentative` recovers the strong map of
compatible presentations from this localized analytic map. It uses the
retained greatest chart of the saturated target, the greatest-chart Hom
equivalence there, and full faithfulness of saturation before and after
localization. `SemilinearAffinoidProbe.boundedPullback` composes the scalar
embedding on the full chart algebra with the bounded pullback along the
strong map at the greatest source and target charts.

`SemilinearAffinoidProbe.isNearIdentity_of_boundedPullback` takes a probe
automorphism in a restriction square over the ambient automorphism. A spectral bound on the difference of
the bounded pullback and the original function gives the probe's near-identity
condition. The identity of the probe presentation is the denominator, and the
recovered strong map represents the restricted automorphism. On each smaller
chart the difference is the bounded restriction of the difference on the
greatest chart. Evaluation at a point of the smaller spectrum agrees with
evaluation at its image in the greatest spectrum.

These are greatest-chart constructions for the compact-domain and section
tests in Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*,
retained `Equish_1996` manuscript, §1.1, printed and PDF pp. 1–2.
Literature ID
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`,
folder SHA-256 `e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`,
PDF SHA-256 `91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`.
