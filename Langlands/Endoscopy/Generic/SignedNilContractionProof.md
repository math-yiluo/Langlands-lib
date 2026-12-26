# Proof of contraction on the signed skew space

The argument specializes the weight construction for a unitary form to the signed antidiagonal form for an arbitrary involution, including the identity. It uses the isotropic flag and diagonal torus constructions of the unitary graded contraction argument. No nonsquare or quadratic generator is needed.

`SignedGrading.coords` uses the coordinate axes in opposite pairs. Pairing with the opposite axis detects each entry, and a vector supported on the middle axis can only be isotropic if it vanishes. Integral reduction of isotropic lines follows from `QuasiSplitUnitary.exists_integral_reduction`. The involution preserves the norm by uniqueness of the spectral norm. Diagonal matrices of powers of $p$ with opposite exponents on opposite axes preserve the form since the entries come from the base field.

Write $S$ for the signed adjoint and $B$ for the product trace with field trace. On the skew space $Y$ we have bracket closure because $S$ reverses multiplication. For skew $z$, trace invariance gives $B(z,Sv)=-B(z,v)$. If $z$ annihilates $Y$, then testing against $v-Sv$ gives $2B(z,v)=0$ for all $v$. Nondegeneracy in the ambient matrix algebra now gives $z=0$.

`skewTriple` applied with the unit matrix completes the given nilpotent to a skew triple. The middle operator $h$ satisfies $h^tJ+J\sigma(h)=0$. Evaluating on an $i$-eigenvector and the conjugate of a $j$-eigenvector shows that the signed form pairs them to zero when $i+j\ne 0$. Thus the grading and positive commutator lifts from `Tempered.relativeWeights` meet the hypotheses of `Tempered.gradedContraction`.

The matrix order is the entrywise valuation ring. Its diagonal degree projections are integral. Conjugating the diagonal torus by an integral isometry gives the required group element in adapted coordinates. The pullback of the order is compact and open because the order is a closed unit ball for the ultrametric sup norm and the given linear injection is a closed embedding. Finally, lift the contracting isometry to $H$ and both skew matrices in the commutator identity through $i$. Equivariance transports the two lattice conditions to $T$.
