# Spherical eigenvalues on ordinary Cartan quotients

This module derives the coset sum used in the spherical function comparison
of Kazhdan–Patterson, *Towards a generalized Shimura correspondence* (1986),
§3, Proposition 3.6. It applies to both the covered and the ordinary model.

Let $K$ be the ordinary integral group, $b$ a decreasing vector of exponents
with last entry zero, $t$ the model's lift at $b$, and $D$ its projection,
the diagonal of uniformizer powers with exponents $nb$.
`cartanStabilizer` is $H=K\cap D K D^{-1}$ viewed inside $K$.
`cartanEmbedding` sends $kH$ to the class of $\kappa(k)t$ modulo the lifted
integral group and the central image. To prove injectivity, project an
equality of such cosets. The projected central element is scalar and its
valuation must be one by the determinant calculation in
`mem_conjIntegral_of_conj_eq_scalar_mul`. Thus the ordinary cosets agree.
Conversely, `t_inv_mul_κ_mul_t_of_antitone` gives exact compatibility of the
lift with conjugation on the stabilizer, proving well-definedness.

For a coset function of value $a$ at $t$, the summand in the spherical
eigenvalue vanishes outside the image of this embedding. On the image we
use representatives $\kappa(k)t$. The coset function is constant there,
so the eigenvalue equals $a$ times `cartanSum`, the sum of
$f_\omega(\kappa(k)t)$ over $K/H$. The general formula uses `finsum` with
its usual zero convention on infinite support. In the local field setting
`sphericalEigenvalue_normalizedCartanFunction` specializes $a$ to the
half-modulus of $D$.

The summand is independent of the chosen representative of $kH$, by the
same calculation with the coset function of value one. For $J\le H$ with
$K/J$ finite, `sum_sphericalVector_cartan` uses the quotient equivalence
$K/J\simeq (K/H)\times (H/J)$ to show that summing over the finer quotient
multiplies the answer by $[H:J]$. Left translating all representatives by
an integral element preserves this sum because it permutes $K/J$.
