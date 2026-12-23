# Component transport at fixed cuspidal rank

This is a calculation for the comparison of normalized Jacquet functors in
`General.RationalRankFace`. The motivation is the compatibility of Aubert
duality with induction and diagram automorphisms in AGIKMS, Appendix B,
§§B.2–B.5. The calculation uses the signed cut complex.

For the rational points of a connected reductive group over a nonarchimedean
local field, `rationalFamilyTwist` uses the standard parabolics indexed by
removed roots. `rationalRankTransport` transports the terminal quotient in
degree $|\Delta|-t$ using the signed action on these roots. For the Levi with
simple roots indexed by $K$, `rationalFaceAction` asks for compatibility of
the ambient and Levi actions with the opposite parabolic and the conjugated
face. `rationalExteriorSign` is the sign on the complement of that face's
root embedding.

Suppose the ambient automorphism is involutive and there is also compatibility
with the standard parabolic in the same Levi coordinates. For $t\le |K|$,
`rationalRankFaceMap_component` shows that applying the restricted ambient
transport after the comparison equals applying the inner transport first
and then comparing, multiplied by `rationalExteriorSign`.

The proof substitutes the prescribed ambient degree in
`FaceAction.oppositeCellMapDegree_apply` and uses `oppositeCellMap_apply`.
The image of the inner simple roots has cardinality $|K|$, so adjoining the
exterior roots to an inner cut of size $|K|-t$ gives size $|\Delta|-t$.
The rational open-cell hypotheses provide the Haar unit used by this map.
