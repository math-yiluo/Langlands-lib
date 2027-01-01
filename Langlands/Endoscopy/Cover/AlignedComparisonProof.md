# From the classical pairings to the prime identities at an aligned choice

`alignedComparison` proves `AlignedComparisonStatement` for a single
aligned quasi-split choice. Let $t$ be its torus point and $\Delta$ the
value of `pinnedWithoutIV` for the inverse datum. For a lift $x$ of $t$
in the cover $X$ and a lift $y$ of $t$ in the auxiliary torus, the two
identities are
$$
  \Delta = d_X(x)\mu(x),\qquad
  \Delta\,\nu(y) = d_X(x)\mu_1(x,y).
$$
Here $d_X$ is `primeOnTorus` with scalar one and the transported pinning
function. The covered maps, their section formulas and the orbit product
square identity are hypotheses.

## The torus argument

In `compare_position`, `RealizesThirdCocycle` supplies an ordinary cocycle
$a$ representing the classical third term and a unique relative character
$I$ that realizes the section ratios for all conjugate positions. Choose
the ratio $k$ at the identity conjugators. The boundary formula for
$ku_0/r$ then has conjugating element $1/1$ and gives the cohomology
agreement with $a$ required by `ParameterFibreStatement`. Its conclusion
gives unique characters $\chi,\mu,\mu_1$ for the root, split and auxiliary
parameters and a comparison for every compatible identification of root
covers. The character $I$ satisfies the relative parameter condition for
this particular $k$ by specialization.

Apply `CharacterSquareStatement` to $r$ to obtain the ordinary cocycle
$r^2$. The square hypothesis gives $\theta^2=L(r^2)\circ\pi_E$ on the
algebraic root extension $E$, where $L$ is the ordinary correspondence.
The criterion therefore gives a unique isomorphism $e:R\to E$ over the
torus fixing the signs and satisfying $\chi=\theta\circ e$. Replace the
third-term character in `PrimeFibreLaw` by the equal ordinary character
of $a$. With this law and the identification, the parameter comparison
gives `ComparedFibre`, including the displayed identities. In particular
$\nu=J(u'/f^*u_0)$ restricts to $\lambda^{-1}$ on the kernel of the
auxiliary projection, and $\mu_1(x,y)=\mu(x)\nu(y)$ holds on the entire
pullback.

## Application to the choice

`FibreComparisonStatement` gives the image $s^{-1}$ of $s_T$ and the
equality $\Delta_{III_1}=1$. It constructs the algebraic root extension
and pinning function and gives the prime fibre law. `MatrixPositionStatement`
uses the same classical cocycle and the covered section formulas to give
`RealizesThirdCocycle`. The torus cover assertion supplies the required
correspondence at the chosen torus. The inclusion of the signs in the
algebraic extension gives genuineness of $\theta$, and compatibility of
the ordinary correspondence with the classical pairing gives the equality
of third-term characters.

For the remaining square identity, represent an arbitrary element of the
root cover by a sign and a tuple of lifts. The sign squares to one, so the
square of $\theta$ is the square of the orbit product. Under the character
map of the analytic dual, $r^2$ becomes $(r_G/r_H)^2$ pointwise. The
projection of the representative is its underlying torus point. The
assumed orbit product equality now gives precisely the required value of
the ordinary character at that point.
