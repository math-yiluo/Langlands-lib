# Integrating on the centralizer quotient of a split regular element

Let $e:E\to\mathrm{GL}_2(F)$ be a topological group isomorphism, with $F$ in the `RCLike` model. Suppose $p^{-1}e(x)p=\operatorname{diag}(a,b)$ with distinct entries. The homeomorphism `splitCosets` sends the class of $y$ modulo the left centralizer of $x$ to the class of $p^{-1}e(y)$ modulo the centralizer of the diagonal matrix. This transports right invariant measures because right translation by $y$ corresponds to right translation by $e(y)$.

`integral_splitQuotient` fixes a regular right invariant quotient measure and an additive Haar measure $dz$ on $F$. There is a single real constant $c$ such that

$$\int f(q)\,d\nu(q)=c\int\varphi(z)\,dz$$

whenever $f$ is continuous and $f([e^{-1}(p(n(z)k))])=\varphi(z)$ for every shear $n(z)$ and unitary $k$. This uses the total Bochner integral convention. The statement permits the zero measure and makes no positivity claim about $c$.

The proof computes the centralizer by comparing matrix entries. It is the full diagonal subgroup and hence commutative. The ambient Haar measure is right invariant by `generalLinear_haar_rightInvariant`. Applying `splitHaar` and `quotientFactors_invariant` to the transported measure leaves just the shear and unitary coordinates up to scale. Integration of a function of the first coordinate absorbs the compact factor's mass into the constant. This internal construction keeps the same constant for ordinary and covering orbital integrals in a common field model.
