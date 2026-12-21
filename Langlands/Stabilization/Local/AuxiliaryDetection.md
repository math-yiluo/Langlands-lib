# Separation and prescribed values for X.3.5 (1)

`AuxiliaryDetectionStatement` gives two nonarchimedean results about
`auxiliaryValue`. They apply to orbital classes with Haar measures fixed,
as in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.4.11, pp. 95–96. Write $B_p(x)$ for the sum at the auxiliary lift
$p$ of X.3.5 (1), vol. 2, p. 1164, evaluated on $x$. This uses the neutral
orbital integral divided by the rational component index and omits
$d(\theta^*)^{1/2}$.

## Separation

The first reduction after the theorem of X.3.5 (p. 1165) uses inversion
of transfer factors. `AuxiliarySeparation` uses `LocalFamily` with source
$\tilde M$ and its elliptic coordinates $e$. The local simultaneous transfer
inputs from Endoscopy are `DescentLaws` and `NonarchimedeanStatement` for
this diagram, the image theorem I.4.11(i). In particular the latter
hypothesis requires the full injective transfer for the chosen family.

For two classes $x,y$ in the orbital quotient, $x=y$ if and only if
$B_{e,p}(x)=B_{e,p}(y)$ on every elliptic coordinate and every strongly
regular matching row there. Thus if $B_{e,p}(x)=s(e,p)B_{e,p}(y)$, then
$x=0$ precisely when $B_{e,p}(y)=0$ at each row where $s(e,p)\ne0$.
Taking all the multipliers zero gives the inversion step for an admissible
class $x=\epsilon_{\tilde M}(f)$ as soon as the proportionalities hold.
The construction of this class and the exceptional-element restriction are
those of the local epsilon map in VIII–IX.

## Prescribing a value

X.7.7 (pp. 1238–1239, before (2)) normalizes auxiliary values of constant
terms away from the distinguished place. `AuxiliaryInterpolation` gives a
sufficient geometric condition for a single such prescription. Use the
consistent transversal of rational matches of $p$. Suppose that every
representative is strongly regular in the ambient group and one of them,
$\gamma_i$, satisfies both conditions below.

* The ambient character is trivial on its full rational centralizer.
* No other representative is rationally conjugate to $\gamma_i$ in the
  ambient group.

For every open neighborhood $U$ of its ambient image and any $z\in\mathbb C$
there is a Schwartz–Bruhat test $f$ supported in $U$ such that
$B_p(f_{\tilde M})=z$. Here `SourceLevi.constant` uses the normalized
restriction of orbital integrals from the ambient group, with the descent
laws from local Endoscopy. The representative can therefore be isolated
inside a chosen open set of allowed support. The conclusion concerns one
row and imposes no other simultaneous cuspidality or character conditions.
