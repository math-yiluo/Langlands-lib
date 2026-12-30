# The two dual cocycles and the character of the quotient

`descentCharacter` proves [DescentCharacterStatement](DescentCharacter.md).
It compares the two representatives used in C. Mœglin and J.-L. Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.7.8(1)–(3),
pp. 894–895, and descends the product character through the signed
relations of VII.7.6, pp. 881–882
(`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).

## The two actions on the lift

Write $s$ for the lift $\bar s_{\rm sc}$ and put
$a(\sigma)=s/\beta_\sigma(s)$. In the ambient group $H$ set
$b(\sigma)=j(s)\sigma(j(s))^{-1}$. The action formula for $j$ and the
commutation of $m_\sigma$ with $j(s)$ give
$$
j(a(\sigma))=m_\sigma b(\sigma)m_\sigma^{-1}=b(\sigma).
$$
The last equality uses centrality of $b(\sigma)$. This is the private
lemma `centralDefect`. Since $g$ kills the preimage of the centre,
$g(a(\sigma))=1$. Equivariance of $g$ then gives
$\gamma_\sigma(g(s))=g(s)$.

## Equality in total degree zero

The orbit map $\sigma\mapsto\beta_\sigma(s)$ is locally constant by
hypothesis, so $a$ is locally constant too. In the commutative group $B$,
$$
\beta_\sigma(a(\tau))a(\sigma)
=\frac{s}{\beta_\sigma(s)}\frac{\beta_\sigma(s)}{\beta_{\sigma\tau}(s)}
=a(\sigma\tau).
$$
This identity and $g(a(\sigma))=1$ give the total cycle $z=(1,a,1)$.
Invariance of $g(s)$ gives the second cycle $t=(1,1,g(s))$. With the
[total differential](../TwistedElliptic/TotalZero.md) the quotient is
$$
t/z=\bigl(1,\sigma\mapsto\beta_\sigma(s)/s,g(s)\bigr)
= D.\mathrm{boundary}(1,s).
$$
Thus `D.classOf` sends $t/z$ to one, so $[z]=[t]$.

## Pairwise comparisons and descent

Write $\omega_H=\mathrm{pair}([z])$. Substituting the equality of classes
into the given pullback $\omega_1\circ p=\mathrm{pair}([t])$ proves
$\omega_1\circ p=\omega_H$, the comparison in (3). The second pullback
$\omega_2\circ q=\omega$ is also an input. Using the given factorizations,
the three clauses of `R.Compatible` for $(\omega_1,\omega_2,1)$ follow as
in (2).

* On $Q_{1,2}$ the two values are $\omega_H(i(r))$ and $\omega(i'(r))$,
  equal by the agreement hypothesis.
* On $Q_{1,3}$ the first value is $\omega_H(k(r))=1$.
* On $Q_{2,3}$ the second value is $\omega(k'(r))=1$. A representative
  $k'(r)$ for each $r$ suffices.

The last two equalities are the assumed consequences of unramifiedness.
The opposite signs in each relation turn agreement into triviality of the
product on that relation. Applying the first equivalence of
[descentProjection](DescentProjectionProof.md) with target $\mathbb C^\times$
gives a unique continuous character $\eta$ on $Q_\infty$. Since the third
character is trivial, its formula reduces to
$$
\eta(\operatorname{project}(x_1,x_2,x_3))=\omega_1(x_1)\omega_2(x_2).
$$
