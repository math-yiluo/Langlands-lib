# The spherical line of the unitary principal series

For an unramified character of the unitary chart torus at an unramified
prime, `UnitarySphericalLineStatement` asserts that the space of
unitary-level fixed vectors in the unnormalized principal series is
linearly isomorphic to $\mathbb C$. The action of an element of the
spherical Hecke algebra is multiplication by the evaluation of its
unitary chart Satake transform at the character.

The source is Cartier, *Representations of $p$-adic groups: a survey*,
Proceedings of Symposia in Pure Mathematics 33, Part 1 (1979). By the
Iwasawa decomposition the $K$-invariant functions in $I(\chi)$ are the
constant multiples of $\varphi_{K,\chi}(mnk)=\delta^{1/2}(m)\chi(m)$
(§3.7, formula (32), printed pp. 143–144; restated in §4.4, printed
p. 152). The Hecke algebra acts on $\varphi_{K,\chi}$ through
$\omega_\chi(f)=\int_M Sf(m)\chi(m)\,dm$ (definition (28) in §4.2,
printed p. 149; computation (35) in §4.3, printed p. 150).

Cartier's $I(\chi)$ and his transform $Sf(m)=\delta(m)^{1/2}\int_N
f(mn)\,dn$ (formula (19)) carry the factor $\delta^{1/2}$. The
unnormalized principal series of $\xi$ used here is Cartier's $I(\chi)$
for $\chi=\xi\,\delta^{-1/2}$. Then $\omega_\chi(a)$ is the evaluation
at $\xi$ of the unnormalized transform. In these chart coordinates that
transform is the finite coset sum $\sum_{q\in G_0/K_0}a(q)\,[\nu(q)]$,
graded by the Iwasawa valuation, and its evaluation at $\xi$ is
`unitarySatakeCharacter c hp ξ a`. A related statement for the
similitude group, in the existence direction, is
`Langlands.Shimura.KottwitzUnramified.SphericalHeckeCharacterRealizationStatement`
in the module `Langlands.Shimura.Unitary.KottwitzSatakeCharacterStatement`.
