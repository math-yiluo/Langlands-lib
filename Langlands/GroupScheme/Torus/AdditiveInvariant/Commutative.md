# Vanishing on finite modules over a commutative ring

`Additive.commutative` is the arithmetic part of the proof of
`TorusAdditiveInvariantStatement`. Let $R$ be a commutative ring finite free
as a $\mathbb Z$-module. If $a$ is additive on short exact sequences of modules
finitely generated over $\mathbb Z$ and takes values in a rational vector
space, then $a(M)=0$ for every $R$-module finite as a set. This applies in
particular to the group ring of a finite cyclic group.

For any nonzero finite module, `finite_step` selects a maximal proper
submodule. Its cardinality is strictly smaller and the quotient is simple.
In the commutative case a simple module is isomorphic to $R/\mathfrak m$ for
some maximal ideal $\mathfrak m$. Thus induction on cardinality reduces the
claim to `Additive.residue`.

Fix $\mathfrak m$. The same induction proves `Additive.primary`. If each
$r\in\mathfrak m$ has a power annihilating a finite module $M$, then
$a(M)=k\,a(R/\mathfrak m)$ for some natural number $k$, positive when $M$ is
nonzero. In a simple quotient $R/I$ such a power kills $1$, so $r\in I$ by
primality. Maximality forces $I=\mathfrak m$.

To find a useful nonzero $M$, `lift_maximal` chooses a minimal prime
$\mathfrak q\subseteq\mathfrak m$. Nonzero integers act injectively on $R$
by freeness and hence avoid $\mathfrak q$. Thus $A=R/\mathfrak q$ is a domain
of characteristic zero, finite over $\mathbb Z$. Localizing gives a number
field $K=\operatorname{Frac}(A)$. Integrality gives a map
$R\to A\hookrightarrow\mathcal O_K$. The ring of integers is finite over
$\mathbb Z$, hence also over $R$. Lying over gives a maximal ideal $P$ of
$\mathcal O_K$ contracting to $\mathfrak m$.

`Additive.residue` uses finiteness of the ideal class group of $K$. For the
positive order $n$ of the class of $P$, write $P^n=(x)$ with $x\ne0$. Then
$M=\mathcal O_K/P^n$ is finite and nonzero. Multiplication by $x$ is an
injective $R$-linear endomorphism of $\mathcal O_K$ with cokernel $M$, giving
$a(M)=0$. Each $r\in\mathfrak m$ acts on $M$ with $r^n$ acting as zero.
The primary calculation now gives a positive integer multiple of
$a(R/\mathfrak m)$ equal to zero. Scalar multiplication by that integer is
injective on a rational vector space, proving the claim.
