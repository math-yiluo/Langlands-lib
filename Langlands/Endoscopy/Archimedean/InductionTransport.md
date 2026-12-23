# Unitary transport between normalized inductions

Waldspurger, *La formule des traces locale tordue*, §2.8, pp. 40–41,
composes a change of inducing representation, character multiplication,
change of variables and an ordinary normalized intertwining operator.
Relation (1) on p. 41 gives the covariance used in §2.9, p. 42, to
associate a twisted representation to a lifted normalizer element. See
also Mœglin–Waldspurger, IV.1.2, p. 429.

`Induction.TransportData` isolates the input at the level of the two
normalized inducing actions $r_P,r_Q$. The automorphism $\theta$ is
bicontinuous and maps the inducing subgroup of $P$ onto that of $Q$.
The character $\omega$ is continuous and unitary. A unitary map $A$ of
the inducing spaces satisfies
$$
r_Q(\theta s)A=\omega(s)A r_P(s).
$$
This includes the normalization factors of the inducing actions.

The Library uses $F(xs)=r_P(s^{-1})F(x)$ with translation on the left.
In this convention the transported section is
$$
D(\theta x)=\omega(x^{-1}) A F(x).
$$
Indeed the argument here is the inverse of the argument in the model
with translation on the right. The inverse in the character gives both
right covariance and relation (1). `TransportData.IsTransport` says
that a unitary $U$ carries the Hilbert vector of every $F$ to the vector
of $D$ multiplied by one positive constant independent of $F$.

`InductionTransportStatement` takes $\theta=\operatorname{Ad}_\delta$,
unitary zero Levi representations and imaginary exponents. It asserts
existence and uniqueness of $U$ and the equation
$$
\pi_Q(\theta g)U=\omega(g) U\pi_P(g).
$$
For any supplied ordinary unitary intertwiner $J$ from $\pi_Q$ to
$\pi_P$, it gives a `TwistedIntertwiner` at $\delta$ with operator $JU$.
The positive factor is determined through Hilbert norms on nonzero
sections. The statement leaves the choice and normalization of $J$ open
and makes no identification of the factor with a Jacobian for particular
measures on the radicals.
