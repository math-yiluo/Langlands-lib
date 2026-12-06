# Free dot-orbit images

Write \(r\) for the matrix size, \(n>0\) for the covering degree, and \(c\in
\mathbb Z\) for the parameter of the cover. The lattice \(\Lambda\) and dot
action are those in `KPExceptionalWhittakerDimensionStatement`. The two
counting results below give the finite calculation in Kazhdan and Patterson,
*Metaplectic forms*, Corollary I.3.6, printed p. 79 (PDF p. 46). The lattice
and the free-orbit images occur in §I.3, printed pp. 77–79 (PDF pp. 44–46).
[Kazhdan and Patterson, *Metaplectic forms*](https://doi.org/10.1007/BF02698770)

`kpFreeDotOrbitImageCount_mul_gcd` proves

\[
\operatorname{kpFreeDotOrbitImageCount}(r,n,c)\,
  \gcd\!\bigl(n,(2c+1)r-1\bigr)=\binom nr.
\]

Subtracting \(\rho\) and taking coordinate residues conjugates the dot action
to permutation of the coordinates in \(\mathbb Z/n\mathbb Z\). The action
on the residue vector has trivial stabilizer exactly when its coordinates
are distinct. Such a vector determines an \(r\)-element subset of
\(\mathbb Z/n\mathbb Z\), and every such subset arises from an enumeration
followed by lifting the residues and adding \(\rho\).

Modulo \(n\), membership in \(\Lambda\) says that all coordinate differences
equal some \(a\) satisfying \(((2c+1)r-1)a=0\). Two vectors therefore give the
same free dot-orbit image exactly when their subsets differ by translation by
an element of that kernel. A translation fixing a subset preserves its sum,
so \(ra=0\). Combining this with \((2c+1)ra-a=0\) gives \(a=0\).
The additive group \(\mathbb Z/n\mathbb Z\) is cyclic, so the kernel has size
\(\gcd(n,(2c+1)r-1)\). Each subset orbit is equivalent to the kernel by
translation from a representative. Decomposing all \(r\)-element subsets into
these orbits gives the product identity.

`KPFreeDotOrbitImageCountCriterion`, proved by
`kpFreeDotOrbitImageCount_eq_one_iff`, asserts that for \(r\ge 2\) there is
exactly one free dot-orbit image if and only if either \(r+1=n\) and
\(n\mid 2(c+1)\), or \(r=n\). The product identity reduces this to equality of
the binomial coefficient and the positive greatest common divisor. For
\(r=n\) both are one, since a common divisor of \(n\) and \((2c+1)n-1\)
divides one. For \(r+1=n\) the binomial coefficient is \(n\), and the greatest
common divisor is \(n\) exactly when \(n\mid 2(c+1)\), using
\((2c+1)r-1=(2c+1)n-2(c+1)\). For \(r>n\) the binomial coefficient is zero.
For \(2\le r\le n-2\), binomial symmetry and monotonicity up to
\(\lfloor n/2\rfloor\) give \(\binom nr\ge\binom n2>n\), whereas the greatest
common divisor is at most \(n\).
