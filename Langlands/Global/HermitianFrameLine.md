# Coordinates at a hyperbolic vector

`IsFrameLineData` records the columns of an isometry fixing $(0,1,0)$ in the frame with coefficient $a$. When $a$ is a unit, `exists_frameLineData` recovers a unit $u$ preserving the line form and elements $p,q$ with $\sigma(p)ap+q+\sigma(q)=0$. The isometry sends $(x,y,z)$ to
$$
(ux+pz,\ y+qz-\sigma(p)aux,\ z).
$$

These formulas follow from `framePair`. Pairing with the fixed vector gives the last coordinate. Apply right linearity (`frameUnitary_right`) to expand in the three standard columns. Applying this to the isometry and its inverse gives both unit identities for the first entry of the first column. The remaining entries and relations follow by pairing the first and last columns with themselves and each other.

`frameLineIsometry` extends a line multiplier by the identity. For $\sigma(a)=a$, `frameRadical` conjugates `framePivot` with middle multiplier one by the interchange of hyperbolic vectors. Its formula is the display with $u=1$.

For a finite free algebra with its module topology and continuous ring operations over a Hausdorff topological ring, `compact_frameLine` places all these isometries in a compact set when $u,p,q$ range over compact subsets of the algebra. The displayed formula is continuous in the parameters at each vector, so `exists_compact_frameUnitary` applies.
