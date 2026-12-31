# Testing the normalized family on adjacent chambers

`PadicAdjacentAxisStatement` is a reduction for the common-Levi step in
AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §1.7 (the regularity discussion and Proposition
1.7.2) and §A.6 (proof of the proposition). It combines the gallery argument
of `PadicSourceGalleryStatement` with extension of individual entries along
galleries in `NormalizedEntryGallery`.

Fix a subgroup \(M\), a family of standard parabolics, and the associated set
\(S\) of parabolics with Levi \(M\). Write \(d\) for `chamberDistance`,
\(I_z(P,Q)\) for the unnormalized operator from the induced model for \(P\)
to that for \(Q\), and \(r_z(P,Q)\) for `normalizingFactor` computed from
the frame, weights and continuous Weil–Deligne pairs. Here \(z\) has finitely
many complex coordinates. The representation of \(M\) may vary with \(z\).

`SameLeviFamily.AdjacentNormalization` asks for two facts for **each ordered
pair** \(P,Q\in S\) with \(d(P,Q)=1\).

* On a dense open set of parameters, the composite
  \(I_z(Q,P)I_z(P,Q)\) acts by the scalar \(r_z(Q,P)r_z(P,Q)\).
* At each purely imaginary parameter the entry has a holomorphic
  representative in the sense of `SameLeviFamily.HasNormalizedEntryAt`.
  On an open set whose closure contains a neighborhood of the parameter,
  this representative agrees with \(r_z(P,Q)^{-1}I_z(P,Q)\). Holomorphy
  uses finite expansions on flat sections relative to \(K\).

The sets and representatives can depend on the pair. The second condition
allows cancellation between the two factors of the quotient.

The reduction assumes that \(S\) is finite and satisfies `ChamberDistance`,
that every nonzero restricted coroot evaluates nontrivially on some chosen
weight, and that \(G=PK\) and flat extensions exist for each \(P\in S\).
It also assumes that on one dense open set the unnormalized family is the
identity on the diagonal and composes for distance-additive triples. This
last hypothesis is the product conclusion in `HasUnramifiedProducts`.

Under these assumptions the adjacent tests imply that at every imaginary
parameter `normalizedValue` is a simultaneous `IsNormalizedValue` and
obeys `SourceAxisLaws`. Its diagonal entries act as the identity and it
composes for **all** triples in \(S\). The diagonal requires no extra
analytic test because its separating set is empty. The statement leaves
the adjacent tests and the unnormalized identities as hypotheses.
