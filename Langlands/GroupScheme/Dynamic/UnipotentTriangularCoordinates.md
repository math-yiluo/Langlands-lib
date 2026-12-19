# Triangularity of the group law in graded coordinates of a dynamic unipotent group

The module `Langlands.GroupScheme.Dynamic.UnipotentTriangularCoordinates`
(namespace `Langlands.GroupScheme.Corepresented`) works with a dynamic
unipotent group \(U = U(\chi)\) given by polynomial coordinates whose weights
for the cocharacter \(\chi\) are positive. It proves two facts. Its group law
is triangular in these coordinates: multiplying by an element changes the
coordinates of weight \(\le i+1\) additively once the coordinates of the
factor of weight \(\le i\) vanish. And the commutator with an element
centralizing \(\chi\) has a first-order term that can be computed over the
dual numbers. These are the triangularity properties behind the change of
variables \(u\mapsto \mathrm{Ad}(u^{-1})Z - Z\) described on the page
[`UnipotentPushforward`](../../Endoscopy/Weighted/UnipotentPushforward.md),
under "Mathematical justification".
The idea is the standard one of the dynamic method: the \(\mathbb G_m\)-orbit
\(t\mapsto \chi(t)\,p\,\chi(t)^{-1}\) of a point \(p\) of \(U\) has
coordinates \(y_j(p)\,t^{d_j}\). It extends to \(t = 0\), and truncating
it modulo \(t^{s+1}\) is a group homomorphism that remembers exactly the
coordinates of weight \(\le s\).

## Setting

\(R\) is a commutative ring and \(F\) a functor from commutative
\(R\)-algebras to groups, corepresented (`e`) by an \(R\)-algebra \(B\). For
a point \(x\in F(A)\), `coord e x : B →ₐ[R] A` is the algebra map
classifying it. \(\chi\) is a cocharacter of the corepresented group scheme
`groupScheme F e`, and `coaction χ` is the induced Laurent coaction
\(B\to B[T,T^{-1}]\). The dynamic unipotent group is the functor
`UnipotentPrimitive.unipotentFunctor χ`, corepresented
(`unipotentCorepresentation χ`) by the quotient
\(C\) = `quotientAlgebra (unipotentIdeal χ)` with grading
`isGrading_unipCoaction χ`. The coordinates are
\(y\colon \mathrm{Fin}\,n\to C\) with
`hbij : Function.Bijective (MvPolynomial.aeval y)`, so \(C\) is the
polynomial algebra on the \(y_j\), and with
`hy : ∀ j, y j ∈ homog (isGrading_unipCoaction χ) (d j)`, so \(y_j\) is
homogeneous of weight \(d_j\). Most results assume `hd : ∀ j, 0 < d j`.

## Results

*General lemmas.*

- `coord_mul_eq_of_mul_eq_bot`: let \(I, J\) be ideals of the test algebra
  \(D\) with \(IJ = 0\). If the coordinates of \(z\) agree with those of the
  identity modulo \(I\), and those of \(v\) modulo \(J\), then
  \(\mathrm{coord}(zv) = \mathrm{coord}(z) + \mathrm{coord}(v) -
  \mathrm{coord}(1)\). The proof writes \(\mathrm{coord}(xy)\) as the
  comultiplication followed by the product map
  (`LinearEmbedding.comul`, `homEquiv_symm_mul`). On a pure tensor \(a\otimes
  b\) the defect is
  \((z(a)-1(a))(v(b)-1(b))\in IJ = 0\).
- `map_injective_of_injective_hom`: the points of a corepresented functor
  map injectively along an injective algebra map.
- `coord_mul_eq_add_sub_of_add` and `symm_mul_apply_add` (pure group
  theory): suppose coordinates \(c\colon G\to M^n\) with positive weights
  satisfy \(c(xv)_k = c(x)_k + c(v)_k\) for \(d_k\le r+1\) whenever
  \(c(v)_j = 0\) for \(d_j\le r\). If \(c(b)\) and \(c(a)\) agree in
  weights \(\le i\), then
  \(c(gb)_k = c(ga)_k + (c(b)_k - c(a)_k)\) for \(d_k\le i+1\). The proof
  applies the hypothesis to \(v = a^{-1}b\): by induction its coordinates
  of weight \(\le i\) vanish. For coordinates \(E^{-1}\) given by an
  equivalence \(E\colon M^n\to G\) this reads
  \(E^{-1}(gE(y+w))_k = E^{-1}(gE(y))_k + w_k\) for \(d_k\le i+1\) when
  \(w_j = 0\) for \(d_j\le i\).

*Orbits.*

- `coord_one_eq_zero_of_homog`: a homogeneous element of \(C\) of nonzero
  weight vanishes at the identity. The orbit of \(1\) is constant, and its
  coefficient in degree \(d\) is \(0\). Hence `coord_one_y`:
  \(y_j(1) = 0\).
- `gOrbitAlgHom`, `gOrbit`, `gOrbitHom`: the Laurent orbit
  \(t\mapsto\chi(t)\,x\,\chi(t)^{-1}\) of a point \(x\) of the ambient group
  \(F(A)\), as a point over \(A[T,T^{-1}]\) with coordinates
  `coord_gOrbit`. `affinePoint_gOrbit` identifies it with the conjugate of
  the constant point by \(\chi(T)\), so it is multiplicative.
  `orbitFun_val` compares it with the orbit map `orbitFun` of \(U\).
- `gOrbit_eq_of_centralizes` and `orbitFun_val_conj`: a point \(z\) whose
  coordinates are invariant under the coaction (the coefficient form of
  centralizing \(\chi\)) has constant orbit. So the orbit of \(zuz^{-1}\) is
  the constant \(z\) times the orbit of \(u\) times its inverse.

*Polynomial lift and truncation.*

- `polyCoord`, `polyPoint`, `polyHom`: the point of \(U\) over \(A[X]\)
  with \(y_j\)-coordinate \(y_j(p)X^{d_j}\) (`polyCoord_apply`). Under
  \(A[X]\hookrightarrow A[X,X^{-1}]\) it maps to the orbit of \(p\)
  (`map_toLaurentHom_polyCoord`, using homogeneity of \(y_j\)). Since the
  orbit is multiplicative and the map on points is injective, so is the lift
  (`ofCoord_polyCoord_mul`).
- `truncAlg A s` = \(A[X]/(X^{s+1})\), and `truncOrbit … s` is the
  composite homomorphism \(U(A)\to U(A[X]/(X^{s+1}))\)
  (`coord_truncOrbit`). `truncOrbit_eq_iff`: two points have equal
  truncated orbits iff their coordinates of weight \(\le s\) agree.
  `truncOrbit_eq_one_iff`: the kernel consists of the points whose
  coordinates of weight \(\le s\) vanish.
- `coord_truncOrbit_sub_one_mem_X` and `coord_truncOrbit_sub_one_mem_pow`:
  every truncated orbit is the identity modulo \(X\). If the coordinates of
  \(v\) of weight \(\le r\) vanish, its truncated orbit is the identity
  modulo \(X^{r+1}\). `map_span_X_mul_map_span_pow`: in
  \(A[X]/(X^{r+2})\) the ideals \((X)\) and \((X^{r+1})\) multiply to zero.

*Triangularity.*

- `coord_mul_eq_add_of_vanish`: if \(v_j = 0\) for \(d_j\le r\), then
  \((xv)_k = x_k + v_k\) for \(d_k\le r+1\) (coordinates \(y_k\)). Apply
  `coord_mul_eq_of_mul_eq_bot` to the truncated orbits modulo \(X^{r+2}\)
  and read off the coefficient of \(X^{d_k}\).
- `truncOrbit_commute` and `coord_conj_eq_of_vanish`: under the same
  hypothesis the truncated orbits of \(x\) and \(v\) modulo \(X^{r+2}\)
  commute, by `coord_mul_eq_of_mul_eq_bot` in both orders. Hence
  conjugation by \(v\) does not change the coordinates of weight
  \(\le r+1\).
- `symm_mul_apply_add_of_mulEquiv`: let \(\Phi\colon U(A)\simeq H\) be a
  group isomorphism and \(E\colon A^n\simeq H\) an equivalence with
  \(E^{-1}(h)_j = y_j(\Phi^{-1}h)\). Then left translations are
  unipotent triangular:
  \(E^{-1}(gE(t+w))_k = E^{-1}(gE(t))_k + w_k\) for \(d_k\le i+1\) when
  \(w_j = 0\) for \(d_j\le i\). This combines `symm_mul_apply_add` with
  `coord_mul_eq_add_of_vanish`.

*Commutators with a centralizing element.*

- `polyHom_val_conj` and `truncOrbit_val_conj`: for \(z\) as in
  `gOrbit_eq_of_centralizes` and \(m = zuz^{-1}\), the polynomial lift and
  the truncated orbits of \(m\) are the conjugates of those of \(u\) by the
  constant point \(z\).
- `dualAlg A` = \(A[\varepsilon]\), `dualConstHom`, and `dualTruncHom A i`:
  \(A[\varepsilon]\to A[X]/(X^{i+2})\), \(\varepsilon\mapsto X^{i+1}\)
  (`dualTruncHom_apply`, `dualConstHom_comp_dualTruncHom`).
- `coord_dual_commutator`: let \(u\in U(A)\) have vanishing coordinates in
  weights \(\le i\), and let \(c = u^{-1}(zuz^{-1})\). Let
  \(\xi\in U(A[\varepsilon])\) (the argument `X`) have coordinates
  \(\varepsilon\,y_j(u)\) for \(d_j = i+1\) and \(0\) otherwise, and let
  \(P = \xi^{-1}(z\xi z^{-1})\). Then for \(d_k\le i+1\),
  \(y_k(P) = \varepsilon\,y_k(c)\), and \(y_k(c) = 0\) when \(d_k\le i\).
  In the proof, comparing coordinates shows that the truncated orbit of
  \(u\) modulo \(X^{i+2}\) is the image of \(\xi\) under `dualTruncHom`. By
  `truncOrbit_val_conj` the truncated orbit of \(c\) is then the image of
  \(P\). Comparing the coefficients of \(X^0\), \(X^{i+1}\) and \(X^{d_k}\)
  gives the claim.
