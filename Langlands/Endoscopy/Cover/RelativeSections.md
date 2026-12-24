# Relative position of two L-embeddings of covered tori

Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2,
Construction 3.3.1 on pp. 53–54, arranges that two embeddings into the same
L-group agree on the dual torus. The second map is itself a composite through
the endoscopic L-group. `RelativeSectionsStatement` starts after this
identification. It applies to a common topological target $B$ over $W$,
including a covered target. `IsTorusLMap` requires a continuous homomorphism
over $W$ with prescribed restriction $j$ on the dual torus. We require $j$ to
be a topological embedding and every element of the kernel centralizing its
image to belong to its image.

Write $t_G,t_H$ for the two cocycles on the source side, including any
cover twists, and $t_r,t_x$ for cocycles with $t_r/t_x=t_G/t_H$. In the
application $t_r$ describes the difference of root covers and $t_x$ the
endoscopic twist relative to the ambient one. For maps $g,h$ from the two
Weil pullbacks there is a unique continuous group isomorphism $e$ with
$h=g\circ e$. It sends $(z,w)$ to $(z k(w),w)$ where $k$ is a continuous
parameter cochain for $t_r/t_x$. In particular the sign of the quotient
follows the direction of the isomorphism in Construction 3.3.1.

`HasSectionRatio` records the equality of the section images up to left
translation by $j(k(w))$, allowing conjugations of $g,h$ by $j(a),j(b)$.
For each such pair there is a unique parameter, given by
$(b/a) k(w)\,{}^w(b/a)^{-1}$. Under `RelativeCharacterStatement`,
`WeilEvaluationStatement` and the indicated torus correspondence, lifting
and pushout hypotheses, all these parameters give a single continuous
character of the fibre product. Its actions on the two kernels are the
standard character and its inverse, as required for the Baer difference.
This is the relative character used on p. 63 and in (4.5.1) on pp. 67–68.
