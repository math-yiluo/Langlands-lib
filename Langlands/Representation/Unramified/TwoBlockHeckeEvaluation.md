# Spherical Hecke evaluation on a two-block section

`HasSphericalHeckeEvaluation` means that a continuous scalar function $b$
satisfies the identity

$$
\int f(g)b(g)\,dg=\omega(f)b(1)
$$

for every spherical Hecke test, where $\omega$ is a Satake character at the
specified parameter. This is an evaluation at one point. Right invariance
and analogues at other points are separate hypotheses when needed.

`hasSphericalHeckeEvaluation_twoBlock` gives this identity at a tuple $z$
for a continuous right spherical $b$. On the upper block parabolic assume
$b(Lu)=\delta^{1/2}(L)C(L_0,L_1)$. For every $a$ the second variable of
$C(a,\cdot)$ has the Hecke evaluation for the second subtuple, and
$C(\cdot,1)$ has it for the first subtuple. No factorization of $C$ is
required.

The proof uses `integrable_integral_parabolicPoint_of_right_sphericalInvariant`
with the lattice of integral rectangles of mass one. Integrating out the
radical gives the normalized constant term of $f$ times $C$. By
`exists_twoBlock_sphericalConstantTerm_expansion` the constant term is a
finite sum of products $\alpha_j\beta_j$. Integrability of the resulting
sum follows directly from the integrable parabolic integrand. In each
one-variable integral compact support of the test and continuity of the
coefficient justify integrating term by term. Integrating in the second
block and then the first gives
$\sum_j\omega_0(\alpha_j)\omega_1(\beta_j)C(1,1)$, since the Satake
character at each subtuple is unique. The sum of character products is
$\omega(f)$ by `satakeCharacter_eq_sum_of_twoBlock_constantTerm`, and the
parabolic restriction at the identity gives $C(1,1)=b(1)$.
