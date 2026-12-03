# Independence of the presentation of a genuine cuspidal segment

`KPCuspidalSegment.memberIsoOfSupportEq` matches the members of two
presentations with equal support, equal base rank and equal length.
It gives an isomorphism at each position after transport along the rank
equality. Equal support therefore determines the ascending family used
in the segment induction of Kaplan, Lapid and Zou, §7.1.

The proof uses the \(n\)-th power of a lift of the scalar uniformizer.
Its commutators with the cover lie in the central kernel, whose exponent
divides \(n\), so this power is central. The absolute value of the
determinant of its projection is a real number \(b\) strictly between
zero and one. If the central element acts on the base by a scalar
\(\omega\), it acts on the member with real exponent \(s\) by
\(b^s\omega\). A member isomorphism intertwines this action and hence
identifies the scalar. The negative of its absolute value is strictly
increasing with \(s\), and the exponents increase with position.
Equal supports give equal ranges for the resulting strictly increasing
real sequences on the same finite ordinal. The sequences agree at each
position. Injectivity of either sequence then forces each support match
to occur at the same position, giving the required isomorphism.

`KPCuspidalSegment.constituents_of_support_eq` transports
`IsKPSegmentSocle` and `IsKPSegmentHead`. After identifying the ranks and
lengths, the uniform block shapes coincide. The factor isomorphisms
preserve the metaplectic tensor predicate by
`IsGenuineMetaplecticTensorProduct.of_block_isos`. Thus the same
comparison and tensor realize the segment induction in the second
presentation. The constituent relation for this induction carries
over with the given representation and central character transported
along the degree equality.

## Source

E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible
representations of metaplectic covers of the general linear group over a
non-archimedean local field*, Represent. Theory 27 (2023), 1041–1087.
See §4.1, (4.3b), p. 1062 (PDF p. 22), for central lifts and §7.1,
Definition 7.1 and Proposition 7.2, p. 1082 (PDF p. 42), for the
segment, the ordered product and its constituents. The retained
source is `kaplan-lapid-zou-2023-classification`, SHA-256
`5441db142174fa200d1f75497283923a5f3121b9f900e537d18e4867d760c9d6`.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)
