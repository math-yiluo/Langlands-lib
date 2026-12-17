# Components at the exceptional fibres

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), proof of Lemma 4.10.2, pp. 71–72, describes the quotient by
the neutral subgroup using component groups at finitely many points.
This module develops the component calculations for the geometric
formulation `NeutralKernelStatement`.

Let \(X\) be locally of finite type over an algebraically closed field
\(k\), and let \(K\) be the smooth affine commutative group scheme in
that statement. A `Support` is a finite set \(D\) of closed points of
\(X\) outside which the residue fibres of \(K\) are connected. It may
include points with connected fibre. For \(v\in D\), `closed_residue`
uses finiteness of the residue extension to show that its field is
algebraically closed and that the map from its spectrum to
\(\operatorname{Spec} k\) is an isomorphism.

`Support.C v` is the quotient of the rational points of \(K_v\) by the
points in the identity component. It is finite and inherits commutativity
from the group of points. `Support.M` is the product of these groups.
`Support.label` assigns to a point over \(v\) its component, using
`componentPointQuotientEquiv` and the homeomorphism of the scheme fibre
with the topological fibre. Its default value away from that fibre is
one. The locus in the fibre with any specified label is closed in \(K\),
since it is the image of a closed connected component under a closed
immersion (`label_closed`).

The multiplicativity argument works at arbitrary points of a test
scheme. For two maps into a fibre group, `comp_mul` chooses a rational
representative of the component of the corresponding point in the
product of the group with itself. The projections and multiplication
preserve membership in a common connected component. The calculation
therefore follows from multiplicativity on rational points. `label_mul`
applies this argument after passage to the fibre.

For a neutral inclusion \(J\to K\), `label_iff` characterizes the image
by triviality of all labels applicable at the given point. This uses the
identity component description in each fibre and connectedness off \(D\).
Conversely, `hit` realizes the prescribed component over any one point
of \(X\). Finally `atPoint` pastes pullback squares to identify the
fibre of \(T\times_k X\to X\) over \(v\) with \(T\), recording a map
from \(T\) and the pointwise inverse identities for the projection.
