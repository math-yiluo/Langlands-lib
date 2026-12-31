# One lattice direction for adjacent standard operators

`RankOneFractionStatement` isolates the one-variable rationality needed to study pole factors for `ChamberClearing`. It is an internal consequence proposed for the weak integral of `StandardIntertwining` in the twisted chamber coordinates of `RationalChambers`. The motivation is the use of rank-one factors in Arthur, *Canonical normalization of weighted characters and a transfer conjecture* (1998), §2, for the half-shift operator used in Waldspurger, *La formule des traces locale tordue*, §2.7, p. 39.

Let $P,Q$ be adjacent along $v$ and let the height lattice $\Lambda$ be full. There is a single $x\in\Lambda$ such that the elements of $\Lambda$ whose realizations lie in $\mathbb R v$ are exactly $\mathbb Z x$. This includes the possibility that the intersection consists only of zero. The choice precedes the inducing representation, quotient measure and coordinate maps.

Take any Laurent fraction $A$ continuing the standard integral from $P$ to $Q$ for a tempered inducing representation. The two coordinate spaces are finite dimensional and the target coordinate map is injective. For any complex twist $z_0$ with $A_{\rm den}(z_0)\ne 0$, the assertion supplies another fraction $D$ continuing the same integral with the same coordinates and measure, satisfying

* $D_{\rm den}(z_0)\ne 0$,
* both supports of $D$ are contained in $\mathbb Z x$, and
* $D_{\rm den}(z)A_{\rm num}(z)=A_{\rm den}(z)D_{\rm num}(z)$ for every complex twist $z$.

Thus $D$ is a fraction in the single character value $z(x)$ and retains the original operator value at the specified point. That point may be outside the convergence domain. The statement assumes a continuation and does not assert invertibility or the absence of poles on the unitary axis.
