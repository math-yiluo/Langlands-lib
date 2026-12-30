# Recovering a logarithmic constant along one cocharacter

This is an internal criterion for separation of the constant term of
logarithmic germs as in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.3.1, pp. 276–278 and II.4.6, pp. 306–307.
It uses a hypothesis on one direction in place of a description by
simple roots for the entire character set.

Let $S$ be a finite family of integral characters in split coordinates.
`LogGerm.LogLine p S` consists of a cocharacter $w$ and a nonzero integer
$d$ such that every $\alpha\in S$ satisfies

$$
\sum_i\alpha_i w_i=d m_\alpha,\qquad p\nmid m_\alpha.
$$

For a characteristic zero nonarchimedean local field $F$ of residue
characteristic $p>5$, `line` maps the one-dimensional split torus into
the given torus by $x\mapsto (x^{w_i})_i$. By `eval_line`, each
character pulls back to the $m_\alpha$-th power of $x^d$.

## An arc in general position

Apply `rootArc` from `LogGermRigidityProof` to the singleton character
$d$. This character is its own rationally independent direction with
coefficient one. The construction gives a sequence $x_k$ tending to
one on which $y_k=x_k^d$ is eventually different from one and
$\log|y_k-y_k^{-1}|_F=s k$ for a real $s$.

By `unitPowerNorm`, raising to the power $|m_\alpha|$ near one preserves
both the absolute value of the difference with the inverse and the
distance to one. Inversion preserves the first absolute value by changing
the sign of the difference, and it preserves the condition of being
different from one. Thus `arc` gives a sequence $b_k$ on the line,
tending to one and eventually off every wall, with every logarithmic
factor equal to $s k$. Finiteness of $S$ gives a common tail. The
argument requires no unit condition on $d$.

## Polynomial recovery

Whenever all the factors equal $z$, a permitted product of positive
length $n$ equals $z^n$. Induction on the span gives a polynomial $Q$
with $Q(0)=0$ for every representative of the positive part. The same
sequence therefore works for every `HasConstantTerm S f c`. For all
sufficiently large $k$,

$$
f(b_k)=P(k),\qquad P(X)=c+Q(sX),\qquad P(0)=c.
$$

This is `recovery`. It assumes the given generic representation of $f$.
It does not assert existence of a logarithmic expansion for arbitrary
functions. If a constant agrees generically with a representative of the
positive part, this formula with zero constant term gives a polynomial
agreeing with that constant at infinitely many integers. The polynomial
is constant, so its value at zero forces the constant to vanish. This
proves `separates`.
