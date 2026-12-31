# Connectedness of the complex symplectic group

`connectedSpace_sp` proves connectedness of the complex symplectic points in the split matrix model. `sp_isConnectedRealPoints` transfers this to the real reductive group `bcComplex .sp n` by identifying the points of its defining equations. The argument works also in dimension zero.

The proof uses elementary symplectic linear algebra. Each transvection lies in the identity component by varying its coefficient continuously from zero. If two vectors have nonzero pairing, a transvection along their difference carries one to the other. Given a point $g$ moving $x$, this allows correction of $gx$ back to $x$ while preserving every vector fixed by $g$. When the pairing of $gx$ with $x$ vanishes, nondegeneracy supplies differences pairing nontrivially with $x$ and $gx$ separately. One of these differences or their sum gives a difference $v=gz-z$ pairing nontrivially with both. Two transvections then suffice, with intermediate vector $x+v$. The differences used in both corrections are orthogonal to the fixed space.

Within a coset of the identity component choose a point whose fixed space has maximal dimension. A correction would strictly enlarge this space, so the point fixes every vector and is the identity. This proves that all points belong to the identity component.
