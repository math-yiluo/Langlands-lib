# Rational classes as the neutral fibre

`Langlands.Endoscopy.StableOrbit.parametrization` proves `ParametrizationStatement`, the group action calculation of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), §1.5.1, p. 14. It uses the recovery of rational classes from the classification of pairs in §1.5.2, p. 15.

For a fixed point $y$ of $\Gamma$ in $Gx$, `neutralPair` takes the pair $(1,y)$. A change of trivialization by $b\in G$ preserves the constant cocycle $1$ precisely when $b^{-1}\sigma(b)=1$ for all $\sigma$, meaning $b\in G^\Gamma$. Thus `neutralPair_eq` identifies equality of the resulting descent classes with the orbit relation of $G^\Gamma$. Passing to the quotient gives an injection `liftRational` whose image under `forgetPoint` is neutral.

Conversely, for a pair $(p,y)$ with neutral ambient class, `liftRational_surj` takes a witness $b$ with $1=b^{-1}p_\sigma\sigma(b)$ for all $\sigma$. This gives
$$
\sigma(b^{-1}y)=b^{-1}p_\sigma\sigma(y)=b^{-1}y.
$$
The point $b^{-1}y$ still belongs to $Gx$, and $(1,b^{-1}y)$ represents the original pair's class. This proves that the injection exhausts the neutral fibre.

By `descent`, forgetting the point corresponds to including the stabilizer in $G$ on cohomology. The composition with `liftRational` therefore gives a bijection onto `Kernel G x`, with the local constancy witnesses supplied by `descent`. For every transporter $g$ to a rational point, the trivial-cocycle clause of `descent` gives the required class of $g^{-1}\sigma(g)$, including the neutral class for $g=1$.
