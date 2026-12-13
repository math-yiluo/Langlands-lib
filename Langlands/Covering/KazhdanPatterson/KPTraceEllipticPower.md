# Conjugacy classes above a regular elliptic power

Let $F$ be a field containing a primitive $n$-th root of unity, with $n>0$.
For $g$ in $\mathrm{GL}_r(F)$, `powerClassFiber n g` consists of conjugacy
classes admitting a representative $y$ with $y^n$ conjugate to $g$.
If $g=x^n$ is regular elliptic, `ellipticPowerClassEquiv` identifies this
fiber with $\mu_n(F)$ by sending $a$ to the class of $a x$.
Consequently `card_powerClassFiber` gives its cardinality as $n$.
This counts the linear classes that can contribute to one power class
when grouping regular elliptic terms in a trace comparison.

## Argument

By `JacquetLanglands.exists_aeval_eq_of_commute_regularElliptic`, a matrix
commuting with a regular elliptic $g$ is a polynomial in $g$. Evaluation
factors through the field obtained by adjoining a root of its irreducible
characteristic polynomial. The matrix ring is nontrivial since irreducibility
forces positive rank, so the resulting field homomorphism into the matrix
ring is injective. Thus an element of the centralizer killed by the power
map comes from an $n$-th root of unity in this field. All of these are
powers of the given primitive root, hence are scalars from $F$.

Conjugate a representative to arrange $y^n=x^n$. By
`glCentralizer_pow_of_regular`, $y$ commutes with $x$. Therefore $y x^{-1}$
is killed by the power map and the preceding argument makes it scalar.
This proves surjectivity. Conversely a conjugator between $a x$ and $b x$
for $a,b\in\mu_n(F)$ centralizes $x^n$, hence $x$, so $a=b$. Finally
`IsPrimitiveRoot.card_rootsOfUnity` supplies the count.
