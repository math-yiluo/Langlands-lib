# Parameters for the good regular elliptic rational classes

The good-class calculation of Flicker and Kazhdan, *Metaplectic
correspondence* (1986), §3, and the determinant correction give a convenient
indexing of conjugacy classes for comparing geometric sums. With the local
`KPGoodRegularSupportStatement` as hypothesis,
`WeilHilbertSymbol.kpTraceClassEquiv` identifies the rational conjugacy
classes having a good regular elliptic representative with pairs consisting of

* a coset of $(K^\times)^n$ represented by $a$ with $a^{r-1+2rc}$ an
  $n$-th power, and
* a rational conjugacy class represented by a regular elliptic $x^n$.

One representative $a$ satisfying the power condition is chosen in each
coset. The map sends the pair to the class of $aI x^n$. The power class in
this indexing depends on the choice of scalar representative. In particular
there is no finiteness hypothesis on the set of scalar cosets.

`kpTraceClassTranslate` descends scalar multiplication to conjugacy classes
and has a left inverse given by the inverse scalar. For injectivity, the
class determines the determinant, and its $(2c+1)$-st power recovers the
scalar coset by `traceDeterminantScalar_of_scalar_mul_pow`. One can then
cancel the chosen scalar. For surjectivity, `good_rational_iff_central_mul_pow`
and `kpTraceRationalCentralScalars_eq` supply a description by an allowed
scalar and a power. The ratio of that scalar to its chosen representative
is an $n$-th power, which can be absorbed in the matrix power without
affecting regular ellipticity.

Finally `kpTracePowerClasses.card_roots` uses `card_powerClassFiber` to
count the ordinary conjugacy classes of possible roots of a fixed power
class. There are exactly $n$ when the field contains a primitive $n$-th
root of unity and $n$ is positive.
