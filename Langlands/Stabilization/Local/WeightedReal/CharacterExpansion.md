# Detecting simultaneous character eigenvectors by finite expansions

This is a derived criterion for the splitting argument of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, V.2.1 (6)–(8),
printed pp. 496–497. It tests how a distribution pairs with character
multiples of a compact test. The criterion lets one check the eigenvector
hypothesis of `CharacterStableProjectionStatement` before passing to the
auxiliary quotient.

In the chart of a geometrically inner twist of a connected reductive real
group $G$, let $N$ be the image of the real derived group. Use the invariant
quotient $A$ for the given source measures and character, with regular
orbital integrals defined using `Transfer.Archimedean.OrbitalStatement`.
The characters $\tau$ below are smooth multiplicative characters invariant
under twisted conjugation and constant on left $N$-cosets. They are the
normalized affine characters used in `characterFibre`.

`ExpandsOn` for a linear form $F$ on compact smooth tests and a finite set
$s\subset G(\mathbb R)$ means that for every test $f$ there are complex
numbers $a_x(f)$ satisfying
$$
   F(\tau f)=\sum_{x\in s}\tau(x)a_x(f)
$$
simultaneously for all such $\tau$. The set $s$ is fixed across tests.
No linearity or continuity of the coefficients is assumed.

For any subspace $M$ of the continuous dual of $A$, generation by its
intersections with the simultaneous eigenspaces `characterFibre` is
equivalent to the conjunction of two conditions.

* Each $\delta\in M$ admits such a finite expansion for its pullback
  $F(f)=\delta([f])$.
* For each allowed $\tau$, the form $f\mapsto\delta([\tau f])$ is again the
  pullback of an element of $M$.

Indeed, if a character separates two points $x,y$ of an expansion, subtract
$\tau(y)$ times the original form from its translate by the multiplier
$\tau$. This eliminates $y$. The corresponding subtraction for $x$ eliminates
$x$, and their difference recovers a nonzero scalar multiple of the form.
If no such pair exists, the trivial character determines the sum of the
coefficients and the form is already a simultaneous eigenvector or zero.

`regularStableDual` annihilates the compact regular stable sum kernel. The
same generation property passes to the intersection of $M$ with this dual
because multiplication by the allowed characters preserves that kernel.
Finally, `realOrbital` has the generation property under the indicated
neutral-stabilizer integrability hypothesis. Each raw orbital generator
has a one-point expansion. This argument applies to the span even when
only a linear combination is known to descend continuously to $A$.
