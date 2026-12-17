# Sections on the geometric point

Let $k$ be a finite field, $\ell$ a prime distinct from its characteristic,
$S=\operatorname{Spec}k$ with its identity structure morphism, and $K$ a
bounded constructible Weil complex on $S$. Write $U$ for the functor
`WeilComplex.forget` to the derived category of adic sheaves on
$\bar S=S\times_k\bar k$. Let $A$ be the constant Weil sheaf with
coefficients in $\overline{\mathbf Q}_\ell$.

`Langlands.Geometry.Perverse.WeilPointSectionsStatement` gives, for each
integer $i$, a bijection of sets carrying zero to zero
$$
 \operatorname{Hom}(U(A[-i]),UK)\simeq
 \Gamma(\bar S,\mathcal H^i K).
$$
The right side is the underlying vector space of
`WeilComplex.cohomologyFrobeniusModule K i`. For a derived Weil map
$f:A[-i]\to K$, the image of $U(f)$ is the section $\mathcal H^i(f)(1)$.
This section is fixed by geometric Frobenius.

This comparison relates the geometric category to the section model of
cohomology in `WeilConjectures.WeilSheaf.Cohomology`. It supplies the point
case of the fixed-vector argument used in BBD, *Faisceaux pervers* (1982),
§5.1.15, printed p. 129. It imposes no faithfulness or fullness condition
on $U$ and makes no claim about descent of arbitrary fixed vectors.
