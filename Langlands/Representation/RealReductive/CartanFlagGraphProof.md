# Differentiating the flag constraints

`cartanFlagGraph` applies `quadraticTangent` to the set of triples in `CartanFlagGraphStatement`. The resulting map vanishes there. For a variation in its derivative kernel, one can linearize every vector-valued quadratic equation valid throughout this set.

For fixed $x,y$ the bracket equation has bilinear part $(N,N')\mapsto [Nx,N'y]$ and linear part $-N[x,y]$. The center constraint is affine, as are the two filtration constraints after testing membership in the respective filtered subspaces. Finally the conjugation identity is the diagonal of the bilinear expression $kNT'-a(kN')$ in the two triples. Taking the two cross terms gives precisely the claimed matrix identity. All these operations use real scalars, including for the equations valued in complex spaces.
