# Large primes, moving determinants and restricted roots

`Unramified.RootBoundsStatement` separates the numerical consequences of
the exponential bound from the root data needed for the shifts. It is a
conjunction of three assertions.

* `PrimeOrderDimensionStatement` asserts that a rational matrix of prime
  order $p$ on a space of dimension $n$ satisfies $p-1\le n$. The
  cyclotomic factor of $X^p-1$ must occur in the minimal polynomial of a
  nonidentity matrix killed by this polynomial.
* `MovingOrderStatement` concerns a finite order integral matrix $\theta$
  of size at most $d$ over a characteristic zero nonarchimedean local
  field $F$ satisfying `ExponentialBound F r d`. The order is positive
  and prime to the residue characteristic $p$. Indeed, if $p$ divides
  that order, a power gives a rational matrix of order $p$. When
  $\det(1-\theta)\ne0$, the assertion also gives absolute value one for
  this determinant, as needed in `MovingDeterminantStatement`.
* `RestrictedCharacterStatement` additionally assumes $p>5$ and a
  `RestrictedCharacters S S' D` with at most $d$ absolute roots. It gives
  `SmallRootCoordinates S`, `TwistRoots F S S' D`, and `UnitPower F`
  for each orbit length and twice that length. Each length is positive
  and bounded by the number of absolute roots. Doubling preserves the
  unit property since $p\ne 2$.

Here `ExponentialBound` expresses $p>e\max(\psi(r),d)+1$, where $e>0$
is the normalized valuation of $p$, $r$ is the absolute rank parameter
and $d$ is the dimension parameter. For $r>0$, $\psi(r)$ is the largest
positive integer $m$ with $\varphi(m)\le r$. The convention at rank zero
is $\psi(0)=0$. The dimension term alone suffices for the order bounds.
The extra small-prime restriction in the third assertion is explicit.

`RestrictedCharacters` presents the absolute roots as a finite set $B$
with an action of $\theta$, and their restrictions as a $\theta$-invariant
family. Each absolute simple direction restricts to zero or to one member
of a rationally independent family $\Delta$. For each root, the absolute
values of its coefficients are bounded by marks whose sums over the
fibers of each nonzero direction are at most six. Grouping coefficients
in these fibers gives the required bound on the coordinates of each
nonzero restriction. The set $S$ consists of exactly these nonzero
restrictions. On the target, $0\notin S'$ and the pullback of every
member of $S'$ by $D$ is an orbit norm or twice an orbit norm. Integral
lifts of nonzero multiples of the coordinate cocharacters imply that
pullback on real characters is injective, so the corresponding source
restriction cannot vanish. These data are hypotheses. The statement
does not classify the root systems or verify the mark bounds for them.

The formulation is derived from C. Mœglin and J.-L. Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (2016), I.6.1
(Hyp) p. 157, II.4.1 p. 300, II.4.6–7 pp. 306–308
(`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
For the numerical bound see J.-L. Waldspurger, *L’endoscopie tordue
n’est pas si tordue, intégrales orbitales*, manuscript of 15 May 2006,
§4.3(3) and §4.4(H1) p. 48
(`waldspurger-endoscopie-tordue-2006-manuscript`, SHA-256
`5d4b25c8b67140aad537efaba3fe509b842ea381c4c9d428f63560ac68a3daae`).
