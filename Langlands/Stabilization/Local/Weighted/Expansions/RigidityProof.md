# Power savings, uniqueness and separation of one lattice class

`rigidity` proves [`RigidityStatement`](Rigidity.md), the split-coordinate
form of (1)–(3) of Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.3.1, printed pp. 276–278
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
Here $F$ is a non-archimedean local field of characteristic zero, $q$ is
the residue cardinality and $|\varpi|_F=q^{-1}$ for a uniformizer $\varpi$.
We work on $(F^\times)^I$ with a finite set $S$ of integral characters.
The radius $d$ is nonnegative and tends to zero at one. For (2) and (3)
we assume $0\notin S$ and $d\le B R$ near one, where $B>0$ and
$R(a)=\sum_i |a_i-1|_F$. Applying these results to the distance
$d(\exp H)=|H|$ of II.1.2, p. 187, requires this comparison in the chosen
coordinates.

## Products and power savings

In (1), `productSaving` iterates `LogGerm.logError`. On each domain
$|\alpha(a)-1|_F>c d(a)$ for all $\alpha\in S$, a factor
$\log|\alpha(a)-\alpha(a)^{-1}|_F$ changes the exponent $r>0$ in a
power-saving bound to $r/2$. Induction on the length gives the result
for any finite list, including repetitions. The empty product acts by one.
The exponent works for every $c>0$, while the bounding constant and the
neighborhood may depend on $c$.

## A sequence avoiding the character kernels

`choose_direction` constructs $w\in\mathbb Z^I$ such that
$m_\alpha=\sum_i\alpha_iw_i\ne0$ for every $\alpha\in S$.
To add a character, choose a coordinate $i$ where it is nonzero and replace
the old direction $w$ by $Mw+e_i$. Each character with nonzero old pairing
excludes at most one integer $M$. If the new character had zero pairing,
its new pairing is its nonzero $i$-th coordinate.

For large $k$ set $b_k=1+\varpi^k$ and $a_{k,i}=b_k^{w_i}$. For each
positive integer $m$, the geometric sum $1+x+\cdots+x^{m-1}$ tends to
$m\ne0$ as $x\to1$. Local constancy of the absolute value away from zero
gives $|x^m-1|_F=|m|_F|x-1|_F$ near one. Inversion gives the formula for
negative exponents. Taking $m=2$ and using $|x|_F=1$ near one also gives
$|x-x^{-1}|_F=|2|_F|x-1|_F$. Thus `generic_arc` gives a sequence tending
to one with the following identities eventually simultaneous for $S$.

$$
 |\alpha(a_k)-1|_F=|m_\alpha|_F q^{-k}>0,\qquad
 \log|\alpha(a_k)-\alpha(a_k)^{-1}|_F
 =\log|2m_\alpha|_F+z_k,\qquad z_k=-k\log q.
$$

The parameters $z_k$ are distinct because $q>1$.

## Almost everywhere germs

For (2) we need to pass between pointwise bounds, generic equality
and equality locally almost everywhere for Haar measure. First,
`generic_atOne` intersects each character kernel with a compact neighborhood
of one. If this intersection $E$ had positive Haar measure, the Steinhaus
theorem would put a neighborhood of one inside $E/E$, hence inside the
kernel. The sequence above contradicts this. There are only finitely many
kernels, so generic equality near one implies equality of the Haar germs.

Suppose a representative $f$ satisfies the power saving and agrees locally
almost everywhere with a logarithmic combination $v$. For $c>0$ the domain
for $R,c$ lies near one in that for $d,c/B$. Since $C d^r\le C B^r R^r$,
we obtain the bound for $v$ almost everywhere near one on the former
domain. Its strict inequalities persist on open neighborhoods. They exclude
every character kernel, and near one the finitely many character values
also avoid $-1$. Thus $v$ is continuous at those points. A violation would
persist on an open neighborhood of positive Haar measure. `dense_near`
and `transfer_saving` therefore give a pointwise bound with radius $R$.
This step uses continuity of $R$ and allows $d$ to be discontinuous.

`LogGerm.radialUniqueness` now gives generic vanishing of $v$. Its
[radial argument](../../../../Endoscopy/Weighted/LogGermRigidityProof.md)
restricts $v$ to $a^{p^k}$ for the residue characteristic $p$, where a
polynomial in $k$ tending to zero recovers $v(a)$ at $k=0$.
Passing back to Haar germs proves `germUniqueness`.

## A common zero for one lattice class

For (3), `classSeparation` takes $v$ in the span of the products belonging
to a single positive-length class $J$ with the same germ as $f$.
Applying `transfer_saving` to $v-c$ and $f-c$ gives generic equality of
$v$ with the constant $c$. This step allows us to evaluate the equality
along the sequence $a_k$, which need not avoid an arbitrary Haar-null set.

For each list in the class $J$, `greatest_generator` shows that
$\max_{\beta\in J}|2m_\beta|_F$ is attained on the list. Indeed, integer
coefficients have absolute value at most one, so the bound on the generators
extends to their integral span by the ultrametric inequality. The list is
nonempty and its characters lie in $S$, so this maximum is positive.
Write $t$ for its logarithm. Every generating product restricted to $a_k$
is eventually a polynomial in $z_k$ with a factor $X+t$. By linearity
`constant_zero` obtains a polynomial $P$ for $v$ with $P(-t)=0$.
It agrees with $c$ at infinitely many distinct $z_k$, so $P$ is identically
$c$. Evaluation at $-t$ gives $c=0$, and generic vanishing gives the zero
germ.

The scaling step on p. 278 takes the maximum of $|\alpha_i(H)|_F$ to one.
At residue characteristic two this leaves $\log|2|_F$ in a maximal factor.
Keeping $2$ inside the maximum and evaluating the polynomial identity at
$-t$ gives a common zero in every residue characteristic. This uses the
single lattice $J$ and requires no linear independence of its products
as germs.
