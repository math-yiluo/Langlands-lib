# Fixed Hermitian tests in both directions

`StandardChart.HermitianTestsStatement` concerns two dynamic parabolics with the same Levi centralizer in a connected reductive group over a nonarchimedean local field. Use a common compact open subgroup $K$ giving the two Iwasawa decompositions. The smooth inducing representation $A$ is nonzero and carries an invariant positive form $b$. Suppose $J$ and $O$ are continued standard operators in opposite directions, each for $A$.

There are fixed compact vectors $f$ and $g$ in the respective pictures and nonzero constants $c,d$ such that

$$ (g,J(z)f)_{K,b} = c, \qquad (f,O(w)g)_{K,b}=d $$

for every $z$ in the regular region of $J$ and every $w$ in that of $O$. The inner products use compact probability measure and are linear in the second argument. The two parameters are independent. No equality of the two constants is required.

This is an internal step toward comparing the sizes of the two standard operators in the regularity problem for twisted chamber operators. It asks for a common choice of Hermitian tests in the two directions, using the dual tests of `Langlands.Representation.Plancherel.ActualCommonLeviContinuedTests` as a starting point.
