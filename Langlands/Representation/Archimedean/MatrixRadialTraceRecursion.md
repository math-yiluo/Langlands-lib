# Diagonal twisted evaluation of matrix trace powers

Let \(E=(E_{ij})\) be the matrix of enveloping-algebra generators of \(\mathfrak{gl}_n(\mathbf C)\). Fix a diagonal twist \(a\) whose entries have invertible pairwise differences in a commutative complex algebra. Put \(b_{ij}=a_i/(a_i-a_j)\) for \(i\ne j\). Suppose a linear evaluation \(T\) satisfies \(a_jT(E_{ij}v)=a_iT(vE_{ij})\) and \(T(E_{ii}v)=D_i(T(v))\) for the indicated Cartan operators \(D_i\).

`MatrixRadialTraceRecursionStatement` expresses the vector of diagonal evaluations \(F_{r,i}=T((E^r)_{ii}z)\), with \(z\) commuting with the matrix units, by

\[
F_{r+1,i}=D_i F_{r,i}+\sum_{j\ne i} b_{ij}(F_{r,i}-F_{r,j}).
\]

Multiplication by \(E\) gives the diagonal derivative and the evaluations \(S=T(E_{ij}(E^r)_{ji}z)\). By the commutator with a matrix power, \(S\) minus the reversed evaluation is \(F_{r,i}-F_{r,j}\). The twisted equality then gives \((a_i-a_j)S=a_i(F_{r,i}-F_{r,j})\). Cancellation of the unit \(a_i-a_j\) gives the recursion. Summing \(F_{r,i}\) over \(i\) gives evaluation of `VermaCentral.gel n r` followed by \(z\).
