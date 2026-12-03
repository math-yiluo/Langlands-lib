# A power bound from a distinguished triangle

`pow_homology_hom₃_eq_one_of_distinguished` works in a pretriangulated
category with a homological functor \(H\) to an abelian category. Let
\(\theta\) be an endomorphism of a distinguished triangle \(T\). Suppose
\(\theta_1=1\) and \(H(\theta_2)=1\). Set \(d=H(\theta_3)-1\). Commutativity
of the triangle morphism gives

\[
 d\circ H(T.\mathrm{mor}_2)=0,
 \qquad
 H(T.\mathrm{mor}_3)\circ d=0 .
\]

The rotation of \(T\), after applying \(H\), is exact at \(H(T_3)\). The
second equation puts the image of \(d\) in the image of \(H(T.\mathrm{mor}_2)\),
which the first equation says \(d\) kills. Lean uses
`ShortComplex.Exact.comp_eq_zero` to obtain \(d^2=0\). Induction proves
\((1+d)^n=1+n d\) in the endomorphism ring. If \(m\cdot 1_{H(T_3)}=0\),
composition with \(d\) gives \(m d=0\), so \(H(\theta_3)^m=1\).

`normalizeIdentityPullback` composes a map \(Ls^*C\to C\) with the
canonical identification \(C\cong L(1)^*C\), transported along a proof
that \(s=1\). `normalizeIdentityPullback_unit_comp` cancels this
identification against its inverse. For a morphism from the pullback of a
triangle to the triangle itself, `exists_normalizeIdentityPullback_triangle`
uses `Functor.mapTriangleIso` on `leftDerivedUpperStarId` to make the three
normalized components into a triangle endomorphism.

`normalizeIdentityPullback_pullbackSquareComparison` applies when the
two endomorphisms in the pullback square are identities. It
identifies the projection comparison with the identity-pullback isomorphism
by `eqToHom_comp_leftDerivedUpperStarCompOfEq_inv_app`. Then
`pullbackSquareComparison_hom_app_comp_map_of_eq_id` identifies their
composite with the identity-pullback isomorphism on the first corner.
Normalization cancels it. These derived pullback comparisons are from
weil-conjectures at commit `a25955cde4f85f67bef3149a6efc3efe20c22132`.
