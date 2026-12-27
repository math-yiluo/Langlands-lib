# Compact complementary products on the adelic Levi

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.2, p. 1228, the factor at a place other than the distinguished
place of a summand is a compact constant term. These factors enter the
estimates in X.7.3, p. 1232, (5)–(6). `LeviProduct.Statement` realizes the
finite-place portion of the complementary product as an adelic test.

Fix a finite set $V$ of finite places and a `FiniteEpsilon.Family` for a
rational twisted proper Levi. For a tuple of allowed local tests, choose
simultaneously at every $i\in V$ a compact locally constant representative
$u_i$ of the normalized constant term in the local Levi orbital quotient.
The theorem also chooses multiplicative homeomorphisms $e_i$ from the
rational points in these local charts to the corresponding place groups.
Their one-place insertions agree with the maps of the given family.

For $s\subset V$, `rest` uses the finite set decomposition of the adeles
to replace the components in $s$ by the identity. Removing $i$ and then
$s$ removes $s\cup\{i\}$. Given any compact adelic test $v$ of the Levi,
there is a compact adelic test whose value at $a$ is

$$
\left(\prod_{i\in s} u_i(e_i^{-1}(a_i))\right)v(\operatorname{rest}_s(a)).
$$

For any adelic levels and finite $W$ containing $s$, this test inherits
the unit condition outside $W$ from $v$. Taking $s$ to omit one place of
$V$ supplies the complementary test used for a finite-place epsilon
insertion. The construction requires no spanning condition on the local
height spaces at the compact factors.
