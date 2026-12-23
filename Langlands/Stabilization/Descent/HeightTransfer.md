# Character heights in the geometric norm diagram

`Langlands.Stabilization.Descent.HeightTransferStatement` isolates the
height comparison in the endoscopic branch of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VI.5.3 (1),
p. 695. It gives sufficient conditions on the norm diagrams for equality
of a pair of character coordinates of the affine heights of VI.1.1,
pp. 592–593.

Let $G,H$ be affine group schemes over a number field $F$ with twists
$\theta,\beta$ and rational characters $\chi,\psi$ invariant under the
respective twists. Use rational origins on both spaces. On a finite set
$V$ take points with coordinates $x_v,y_v$. Off $V$ take representatives
$\xi_v,\zeta_v$ of the distinguished compact cosets. As for
`SupportHeightStatement`, these representatives must belong to the
underlying compact subgroups almost everywhere.

## Diagram hypotheses

`HeightTransfer.Matches` uses the Library's geometric
`Endoscopy.SimultaneousTransfer.NormChart`. For each place the completion
is embedded into an algebraically closed field $E$ over $F$.
`project` is the canonical comparison for points of a base change,
`liftPoint` extends a local point to $E$, and `evaluate` evaluates a
global character on such geometric points.

For the prescribed pair at each place, require a chart with pinned tori
$T,T'$, quotient map $q:T\to T'$, and origins $e,e'$ in which

* the two geometric points are `Related`, meaning that they are twisted
  conjugates of $t e$ and $q(t)e'$ for a common $t\in T(E)$,
* $\chi|_T=\psi|_{T'}\circ q$ on geometric points,
* $\chi(e)=c\,\psi(e')$ over $E$, for the image of a **single**
  $c\in\mathbb G_m(F)$ independent of the place.

Here `Line` is $\mathbb G_m$ and `taut` is its identity character.
The charts may vary with the place. The pair to be matched is
$(x_v,y_v)$ on $V$ and $(\xi_v,\zeta_v)$ outside $V$.

## Conclusion and scope

The two `SupportHeight.height` values are equal. In particular, vanishing
on the endoscopic side implies vanishing in the compared coordinate on
the original side. The rational shift allows for different origins in
the global coordinates and in the pinned diagram.

MW use ellipticity to compare the height spaces. The statement here
assumes the character restrictions and the alignment of the origins for
one pair of characters. It does not construct the charts from an
elliptic datum, identify all invariant characters, or deduce a global
rational representative from matching local classes.
