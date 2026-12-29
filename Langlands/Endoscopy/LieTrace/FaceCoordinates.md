# Computing a face weight in Iwasawa coordinates

This is the weight calculation for the regular case of Waldspurger,
*Une formule des traces locale pour les algèbres de Lie p-adiques* (1995),
III.3(d) and (f), pp. 49–50. It specializes the two factors of
`orbitalFaceWeight` to a parabolic with Levi \(L\) containing \(M\).

`RefinesFace A Q C B p` specifies the compatibility used in this
calculation. Here \(A\) gives heights for \(M\) in \(G\), \(C\) gives
coordinates for \(L\) in \(G\), and \(B\) gives heights for \(M\) in \(L\)
using the roots `leviRoots R Q`. The coordinates give \(G=L U K\), with
\(L\) normalizing \(U\). The two embeddings of \(M\) agree. The outer
compact subgroup is the one for \(A\) and contains the image of the
compact subgroup for \(B\). For every lower chamber \(S\) the radical
of \(Q\cup S\) contains both \(U\) and the image of the lower radical.
Writing \(p(l)\) for the linear image under \(p\) of the logarithmic
character height of \(l\), this height vanishes on each lower radical
and the lower compact subgroup. The projected height of \(m\in M\)
for \(A\) is the sum of \(p(m)\) and its projected height for \(B\).
The existence of such nested data is a hypothesis.

With \(g^{-1}\) the translation in `OrbitalFaces`, `facePrime` is
\(u_Q(H_Q(kg^{-1}))\). It uses `faceHeight` to choose a chamber above
\(Q\) and `splittingFunction` for the prime value. `FaceCoordinatesStatement`
asserts local constancy in \(k\) and the identity
\[
 \operatorname{orbitalFaceWeight}(Q,g,l n k)
     = v_M^L(l)\,u_Q(H_Q(kg^{-1}))
     \qquad(l\in L,\ n\in U,\ k\in K).
\]
The first factor is obtained by translating all lower heights by the
same vector. The second uses the fact that the lower relative heights
are perpendicular to the face space and disappear under projection.
This is a pointwise identity before the change of measures in III.3(d).
