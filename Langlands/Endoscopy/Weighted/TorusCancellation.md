# Removing torus denominators from norms in a polynomial chart

`TorusCancellationStatement` isolates a local algebraic step in the use of
Arthur, *The local behaviour of weighted orbital integrals*, §3, (3.1)–(3.9),
pp. 236–239 and Corollary 4.3, p. 244. The application to logarithmic
integrals uses only polynomial representatives of the **norms** near the
identity, as in Arthur, §6, pp. 252–254 and Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.2 (3),
pp. 187–189 and II.1.5, pp. 195–196. This derived version assumes explicit
bounds on the rational expression. It does not establish the geometric
limits that give those bounds.

Let $b$ be split torus coordinates and $x$ integration coordinates. The
space `space F I ι D` consists of finite sums of $b^\beta p(x)$, with
integral characters $\beta$ and polynomials of total degree at most $D$.
The torus variables carry no degree bound.

1. `RepresentationStatement` expresses every such function as a polynomial
   in the entries of $b$, their inverses and $x$. The degree bound in $x$
   holds after **arbitrary** substitutions for the first two lists, as
   required by `LogChart`. Split each exponent into its positive and negative
   parts and extend by linearity.
2. `DivisionStatement` takes a primitive character $\alpha$, meaning one
   admitting an integral cocharacter $\nu$ with pairing one. For each $x$
   in a nonempty open set suppose $f(b,x)$ vanishes on $b^\alpha=1$ near
   the identity. Then $f=(b^\alpha-1)g$ everywhere with $g$ in the same
   space. Indeed, retract $b$ onto this kernel by
   $r(b)=b\nu(b^\alpha)^{-1}$. For fixed $x$ in the open set,
   $f(r(b),x)$ is Laurent polynomial and vanishes near one. Clearing
   monomials and using polynomial uniqueness on an open box extends this
   to all $b$, then polynomial uniqueness in $x$ extends it to all $x$.
   The difference between a character at $b$ and at $r(b)$ is divisible
   by $b^\alpha-1$ by the finite geometric sum, also for negative exponents.
   This operation leaves each factor $p(x)$ unchanged.
3. `NormStatement` allows repeated primitive factors. Let $T$ be a dense
   set on which their product $d$ is nonzero. For $b$ near one in $T$
   and all $x$ suppose a vector $f$ of functions in the space satisfies
   $$\|f(b,x)\|=|u(b)d(b)|\,W(b,x),$$
   where $u$ is continuous at one and nonzero there. Assume $W$ is bounded
   above near one in $T$ for each $x$ in an open set, with a strictly
   positive lower bound there at one chosen $x_0$. Over an ultrametric
   field $|u(b)|$ is constant near one. For each such $x$, density and
   continuity therefore extend a bound by a constant times $|d|$ to a
   neighborhood of one. Divide out one wall at a time in every component
   using the second clause. The norm equality on $T$ persists with the
   remaining factors. Scaling the result by $u(1)^{-1}$ gives a vector
   $g$ of the same degree bound with $W(b,x)=\|g(b,x)\|$ near one in
   $T$ for all $x$. The lower bound forces $g(1,x_0)\ne0$.

In characteristic zero a factor $t^m-1$ for a positive integer $m$ can
contribute $t-1$ to $d$ and $1+\cdots+t^{m-1}$ to $u$. Its value in the
second factor at one is $m$, whose absolute value need not be one.
The module states these results without proving them.
