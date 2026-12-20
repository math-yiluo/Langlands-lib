# Uniform trace directions for unipotent radicals

Let $q$ be a regular elliptic matrix in $\mathrm{GL}_{m+1}(F)$ over a nonarchimedean local field. Fix a neighborhood $U$ of zero in the matrix algebra. `KPEllipticTraceDirectionsStatement` says that, for all sufficiently small $z\in F$, every conjugate $N$ of every proper standard parabolic's unipotent radical admits a matrix $X\in U$ with

$$\operatorname{tr}(qX)=z,\qquad 1+tX\in N\quad(t\in F).$$

The neighborhood of admissible $z$ is independent of the parabolic and the conjugating element. This local linear algebra result is useful for constructing characters of small compact subgroups with nontrivial restrictions to all such radicals.

## Proof

For a block shape and a conjugating element $x$, ellipticity rules out membership of $x^{-1}qx$ in the corresponding parabolic. Some entry $d$ strictly below the block diagonal is therefore nonzero. Conjugate the transposed matrix unit, multiplied by $z/d$, by $x$. Its trace pairing with $q$ is $z$ by cyclic invariance, and adding any scalar multiple of it to the identity gives a conjugated elementary transvection in the required radical.

The same choice of entry works on a neighborhood of $x$. The resulting matrix depends continuously on $(z,x)$ there and vanishes at $z=0$. Compactness makes the choice of neighborhood of zero uniform over the integral subgroup. The Iwasawa decomposition extends this to all conjugations because upper triangular elements normalize the standard radical. Finally there are only finitely many block shapes. This argument derives the result directly from the Library's parabolic membership criterion, ellipticity and Iwasawa decomposition.
