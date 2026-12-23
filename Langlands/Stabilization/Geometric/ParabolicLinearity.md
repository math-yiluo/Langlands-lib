# Linearity of the parabolic forms

Arthur, *A stable trace formula III. Proof of the main theorems*, p. 18, gives the parabolic sums. In the proof of Corollary 3.3, pp. 40–41, one passes from product tests to their linear span. This module gives the linear algebra of that step for the sums of `ParabolicForms` and for expansions supported on the basis elements that contribute to an individual test.

For a family of complex linear forms $L_i$ on $T$, `finiteTests L` consists of those $t$ for which $L_i(t)$ is nonzero at only finitely many $i$. Addition puts the support inside the union of the two original supports. Scalar multiplication can only decrease support. Thus these tests form a submodule. By `finiteTests_of_products`, support finiteness on generators suffices on the whole product span, even if there is no single finite set of indices that works for every generator.

`finiteForm` sums the forms when support is finite at each test. Its proof uses additivity of the finite-support sum and commutation with scalar multiplication. `productForm` first restricts the family to a product span using the preceding submodule argument.

Assume `P.FiniteAt f` for all tests $f$. Applying `finiteForm` inside the finite Weyl sums gives `invariantParForm`, `endoscopicParForm`, and `stableParForm`. The evaluation lemmas recover the three original expressions, retaining the individual auxiliary weights in the stable case. The finiteness hypothesis on these parabolic sums is an input.
