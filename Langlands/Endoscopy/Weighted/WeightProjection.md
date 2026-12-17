# Projection of the weight polytope to a twisted Levi space

`WeightProjectionStatement` is the Euclidean part of the weight descent
in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.3,
pp. 142–144. It states a projected hull formula. Passing to that formula
from the spectral weight also requires the comparison in `WeightHull`,
the Iwasawa height projections on p. 144 and the identification of the
projected hulls. No group or height realization is asserted here.

## Spaces and the displacement

The symbol `R` in Lean denotes a root set of the connected centralizer.
The space `a` is the flat of the Levi called \(R\) in the paper.
Use \(b=\mathfrak a_{\widetilde M}\) and
\(z=\mathfrak a_{\widetilde G}\), with \(z\subseteq b\subseteq a\).
Require \(z\) to be central for the root set. Other central directions
may occur. The same inner product on \(E\) is used throughout.

`IsTransverseOffset` takes \(\xi\in a\cap b^\perp\) outside every
proper sum \(b+L\subsetneq a\) for Levi flats \(L\subseteq a\).
The statement includes existence of this displacement. When the coefficient
`GMFamily.dDescent b z a L` is nonzero, the intersection
\[
  (L\cap z^\perp)\ \cap\ (\xi+(b\cap z^\perp))
\]
consists of one point. `GMFamily.descentSection` takes the set \(Q_L\)
of roots positive there. For a chamber \(S\) of \(a\), the convention
is to record only strictly positive roots. Hence the chambers refining
this face are those satisfying \(Q_L\subseteq S\).

## Identity

For a positive orthogonal set \(Y_S\) on \(a\), let \(P\) be its convex
hull and \(P_L\) the hull formed using the refining chambers for \(Q_L\).
Write \(V=b\cap z^\perp,\ U=a\cap b^\perp,\ W_L=a\cap L^\perp\).
The formula for every transverse displacement is
\[
 \operatorname{vol}_{V}(\operatorname{pr}_V P)
 = \sum_L d_L\,\operatorname{vol}_{W_L}(\operatorname{pr}_{W_L} P_L).
\]
Here `leviFaceWeight` is the volume on the right. The factor \(d_L\) is
the absolute Jacobian of addition
\(U\oplus W_L\to a\cap z^\perp\), taken as zero for a nonisomorphism.
Consequently the value of the section for a zero coefficient is immaterial.

This formulation comes from subdividing the projection of the hull.
Maximizing the linear form given by \(\xi\) in each fibre selects faces
whose normals meet \(\xi+V\). The contributions of full dimension in
the projection use the determinant of projection from \(W_L\) onto \(V\),
equivalently the addition Jacobian since \(U\) is perpendicular to \(V\)
in \(a\cap z^\perp\). The formulation includes positive orthogonal sets
with zero lengths on some walls. The subdivision and its volume formula
are proof obligations of the statement.
