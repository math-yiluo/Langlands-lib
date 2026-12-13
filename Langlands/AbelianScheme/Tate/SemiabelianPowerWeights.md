# Semiabelian weights for iterates and changes of frame

`HasSemiabelianPowerWeights q T i` requires the semiabelian weight conditions
on $(T^m,i)$ for $q^m$ after every extension of scalars to the complex numbers,
for all positive $m$. In particular the toric image remains the full
eigenspace of eigenvalue $q^m$.

For a split semiabelian presentation with a model Frobenius power and a
prime invertible in the geometric field, `exists_hasSemiabelianPowerWeights`
gives a common positive exponent $n$ such that $T^n$ has this property for
$q^n$, where $q$ is the size of the model field. Use the quotient map followed
by the comparison with the Tate module of an abelian variety over a finite
extension. Its kernel is the image of the toric map. At the common power,
the kernel action is scalar and the map intertwines the middle action with
a power of abelian Frobenius. Induction raises this pair of equations to
any further power. After extending scalars, the weight theorem for powers of
abelian Frobenius and the scalar kernel argument give the required decomposition.
The original exponent comes from the model before choosing complex scalars.

`HasUniformTateFiltration T H q` asks for a positive $d$ and a square-zero
filtration for $T^d$ and $H-1$ whose kernel action has the preceding power
weights for $q^d$. If a change of frame intertwines $T^r,H$ with a pair having
this property for $q^r$, where $r$ is positive, `of_equiv_pow` gives it for
$T,H$ and $q$. Compose the embedding of the kernel with the inverse frame,
transport exactness and the image equality by bijectivity, and use exponent
$rd$. The kernel operator and toric map stay unchanged.
