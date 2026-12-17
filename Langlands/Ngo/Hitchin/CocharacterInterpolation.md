# Interpolating the transitions of the geometric modifications

`CocharacterInterpolationStatement` describes the transition used to
interpolate the geometric homomorphisms of Ngô, *Le lemme fondamental
pour les algèbres de Lie* (Publ. Math. IHÉS 111, 2010), Proposition
5.5.1, p. 98. The identification of individual component groups in
Proposition 4.10.3, p. 72, is separate from this construction.

Consider a smooth separated curve of relative dimension one over a field,
a parameter family $a$, a toral map étale above the regular open, and
an étale splitting scheme $P$ over the curve. Fix a rational mark and a
lift to $P$. Work over the pointed base $S$ with its tautological toral
lift and its constant outer frame at the mark. Assume a smooth commutative
centralizer with affine specializations on geometric curves and a regular
torus chart. Write $M,N$ for the character and cocharacter lattices of
the given root datum.

A `FramedModification` is a marked square with a regular torus frame
on its étale piece restricting to the specified lifts at the mark. Write
$u$ for the overlap unit obtained from the equation of the marked lift.
For $\nu\in N$, `HasCocharacterValues` specifies the transition $g$ by
$$
\chi(g)=u^{\langle\chi,\nu\rangle}\qquad (\chi\in M)
$$
in the chart restricted to the overlap. The gluing convention translates
the frame on the open piece by $g$ to obtain the frame on the étale piece.

Let $q_p$ be homomorphisms from $N$ to the Picard component groups at
geometric points $p$ of $S$. `MatchesGeometricModifications` is the
hypothesis that on every such geometric curve, for every framed square,
the class of each torsor with the displayed transition is $q_p(\nu)$.
It only concerns individual geometric curves.

The conclusion `InterpolatesByCocharacters` gives a **single** framed
square of the entire pointed family and a transition $g_\nu$ on it for
every cocharacter, with the displayed character values. Every geometric
test of $g_\nu$ gives class $q_p(\nu)$ in the sense of
`GivesGeometricClasses`. The construction of global torsors with these
transitions is the subject of `PicardModificationStatement`.
