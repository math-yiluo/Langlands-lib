# Component action on the Aubert comparison between supports

The signed face comparison in `Twisted.RankFace` uses the terminal quotients
at a fixed rank. This calculation transfers it to the duality functors in
`General.RationalAubertFace`. Its motivation is AGIKMS, Appendix B, §§B.2–B.5.

Let $A,B$ be finite-length representations of the ambient rational group with
cuspidal supports represented by sets $I,J$ of equal cardinality $t$. Fix a
compatible action on the conjugated face, with involutive ambient action and
compatibility also for the standard parabolic. Given a linear transport from
$A$ to $B$ intertwining the ambient action, `rationalAubertFaceApp_component`
compares the two orders of applying transport and the face map
$D_L r_{\bar P}\to r_P D_G$. Transport after the map equals the map after
transport multiplied by the sign on the exterior roots. The two supports may
differ. The formula uses the support isomorphisms on the ambient side and
the rank isomorphisms of opposite restriction on the Levi side.

`Transport.viaIso` changes coordinates using two isomorphisms.
`LeviCompatibility.restrict_viaIso` proves that this change preserves a
scalar in the comparison, using the Jacquet square for the inverse ambient
isomorphisms. `rationalAubertIsoAtRank` and `rationalAubertFaceLeviAtRank`
express both sides using the common rank. For $t\le |K|$ the result then
follows from `rationalRankFaceMap_component`. For $t>|K|$ both comparison
maps are zero by definition, so the equality holds for any scalar.
