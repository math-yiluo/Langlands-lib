# A nonzero outside test of square form

`OutsideRootStatement` is an elementary polarization lemma for the complementary factor in the [adelic tensor](IdentityTensor.md). Its application is to the choice of fixed tests in the comparison of Arthur, *The Endoscopic Classification of Representations*, §7.4, and Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §8.4. The lemma uses the complex polarization identity and does not attribute a positivity result for these factors to either source.

`OutsideSpace` specifies a complex subspace of integrable roots on a measured group and a complex subspace of tests. For roots $f,g$ and every $z$ the integrand in
$$
K(f,g)(z)=\int_Y \overline{f(y^{-1})}\, g(y^{-1}z)\,d\mu(y)
$$
must be integrable. The function $K(f,g)$ must belong to the test subspace. This is the convention for the fixed factor of `IdentityTensor.value` at $f=g$.

A complex linear functional on the tests is nonzero somewhere on the span of these products if and only if it is nonzero on some $K(u,u)$. This is a statement about a single functional. It requires neither positivity nor a Hermitian symmetry. Nonvanishing on the product span needs independent justification in any application, since the tests may form a larger space.
