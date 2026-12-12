# A Cartan cell estimate for higher powers

`cartanLatticeMemLp` adapts the lattice cell argument of `KPCasselmanIntegralAssembly` to a real exponent $2t$ with $t>0$. The coefficient norm $f$ descends to the central quotient using the unitary central character. For each nonnegative multi-index $d$, take the union of the projected double cosets for the finitely many allowed translates. The cells cover the quotient. A finite union bound gives volume at most a constant times $\prod_i w_i^{d_i}$.

Suppose $f$ is bounded on each such cell by $C\prod_i a_i^{d_i}$ with $a_i^2 w_i^{1/t}<1$. Raising this estimate to $t$ gives rates $a_i^t$ with $(a_i^t)^2 w_i<1$. Apply `finiteLatticeCellL2` to $|f|^t$ with these rates and polynomial degree zero. The norm power criterion `memLp_norm_rpow_iff` then gives $f\in L^{2t}$. The volume and coefficient estimates allow overlapping cells.
