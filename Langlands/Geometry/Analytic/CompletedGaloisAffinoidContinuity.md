# Affinoid continuity for the completed absolute Galois action

Let \(F\) be a finite extension of \(\mathbf Q_p\) and put
\(C=\widehat{\overline F}\), with the absolute Galois group of \(F\) in its
Krull topology. For a compatible analytic space \(X\) over \(F\),
`isContinuousSemilinearAction_completedGaloisAnalyticAction` proves that
`completedGaloisAnalyticAction p F X` satisfies
`IsContinuousSemilinearAction`. This action on the scalar extension of
\(X\) to \(C\) is `coefficientAnalyticAction` composed with the completed
coefficient action: \(\sigma\) first becomes its completed coefficient
automorphism \(\sigma_C\), the continuous extension of \(\sigma\) to \(C\),
an isometric automorphism of \(C\) over \(F\). Then \(\sigma\) acts by
`coefficientLift`, the Cartesian lift over the inverse
\(\sigma_C^{-1}\): `fieldMap_coefficientLift` identifies the field component
of this analytic automorphism as `coefficientFieldMap` of
\(\sigma_C^{-1}\), not of \(\sigma_C\). The inverse accounts for the opposite
orientation of the field projection. Pullback along field maps reverses
composition; because the inverse is used, `coefficientLift_mul` shows that
the lifts compose as a left action. The predicate
`IsContinuousSemilinearAction` is the following test at the identity. For
every probe \(U\) of the structure `SemilinearAffinoidProbe` (the full
domain of a single chart), every bounded section \(s\) on \(U\) and every
\(\varepsilon>0\), there is a neighbourhood of \(1\) all of whose elements
\(g\) satisfy `IsNearIdentity`: the action of \(g\) restricts to an
automorphism of \(U\) over it, and on a common representative of \(U\) the
pullback of \(s\) along this automorphism, after the coefficient embedding
of its field component, differs from the pullback of \(s\) itself by at
most \(\varepsilon\) at every point of the spectra of the chart algebras.

## Proof

Every object of the compatible analytic localization comes from a
compatible atlas, chosen by `localizedObjectEquiv`. On this representative,
`isContinuousSemilinearAction_coefficientAnalyticAction` reduces the
affinoid tests to continuity of the scalar orbits
\(\sigma\mapsto\sigma(t)\) in \(C\). The normed algebra structure induced
by `completedFieldEmbedding` has the same algebra map as
`completedNormedAlgebra`, so the two structures are equal. Transport along
this equality turns `continuous_galoisCoefficientOrbit` into continuity of
the orbits for the coefficient action that the Cartesian lifts use.

## Source and scope

Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*, retained
`Equish_1996` manuscript, §1.1, printed and PDF pp. 1–2, assumes all
analytic spaces Hausdorff. It calls an action of a topological group
continuous when the map to the automorphism group is continuous. The
topology on the automorphism group is given by finite families of compact
analytic domains with analytic functions on them. Example 1.1.1(i), p. 2,
states that the Galois action on \(X\widehat\otimes\widehat{k^a}\) is
continuous for every \(k\)-analytic space \(X\). The theorem here takes
\(k=F\) finite over \(\mathbf Q_p\). It checks the affinoid tests of
`IsContinuousSemilinearAction` for the probes of the Library, not
continuity for the topology defined by all compact analytic domains. It
also takes no Hausdorff hypothesis on \(X\). The registered folder is
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`,
SHA-256 `e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`.
The PDF member has SHA-256
`91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`.
