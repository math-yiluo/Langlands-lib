# From return-map orbits to a cycle of places

Let $e:J\to G$ be the centralizer embedding in a local orbit list. Suppose $f e=eF$ for the two Frobenius endomorphisms. For $d=n+1$ use the shift of `CyclicLang` on $G^d$ and the componentwise embedding $e^d$ of $J^d$. The integral fixed subgroup is the diagonal of $K^f$.

`LocalOrbits.cycle` has the same index set as the given list. Test each coordinate, take the diagonal representative for index $i$, and put its twist $z_i$ in the first factor with identity entries elsewhere. The defect equation follows because the shift changes a constant tuple only at its first coordinate. Stability of the test is coordinatewise. Projecting an equality of translates to coordinate zero proves separation.

## Coverage

Take a representative $g$ passing the tests such that $e^d(a)$ equals $g$ divided on the right by its shift. Let $p_0=1$ and $p_{j+1}=a_{j+1}p_j$. Then the successive equations give $g_j=e(p_j)g_0$, and the return equation reads

$$
 e(a_0 F(p_n))=g_0 f(g_0)^{-1}.
$$

This is `unfold_equation`. Apply the local coverage property at $g_0$ and let $b$ be the resulting multiplier in $J$. The componentwise multiplier $p_j b$ takes the diagonal representative to the class of $g$. This also explains why a single list suffices even when the degree is greater than one.

Finally `cycle_level` identifies each stabilizer in $J^d$ with the diagonal image of the stabilizer in $J$. Indeed `stabilizes_diagonal` forces all the embedded coordinates to agree. Injectivity of $e$ gives equality in $J$ as well.
