# Twisted operators on normalized inductions

Waldspurger, *La formule des traces locale tordue*, §2.8(1), p. 41,
and §2.9, p. 42, constructs the twisted representation attached to a
lifted normalizer element from an operator at one point of the torsor.
This is the construction used in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, IV.1.2, pp. 427–429.

Given an ordinary Hilbert representation $\rho$ and a point $\delta$,
`TwistedIntertwiner` consists of an invertible bounded operator $T$ with
$$
\rho(\operatorname{ad}_\delta(g))T=\omega(g)T\rho(g).
$$
`extend` gives the ω-representation $\widetilde\rho(g\delta)=\rho(g)T$.
The intertwining equation is exactly what is needed for the right action law.

`InducedOmegaCharacterStatement` takes $\rho$ to be normalized induction
from an irreducible unitary representation $\sigma$ of the full Levi. Its
restriction to the zero Levi is the inducing representation, with exponent
$\nu$ specified by $\sigma(\exp Y)=\exp(\nu(Y))\,1$ on the split part.
This includes the inducing representations in `NormalizerLift.IsElliptic`.
The statement takes the operator $T$ as input. Constructing a normalized
intertwining operator from a lift is a separate step.

There is a linear bound on compact-type multiplicities for $\rho$, with
the same constant for every complex height twist. For any fixed Haar
measure and height parameter $z$, there is a distribution $D$ on twisted
tests such that in every chart the trace for the twist of the extension
of $aT$ equals $aD(f)$ for all $a$ on the unit circle. This includes the
character of the twist of $\widetilde\rho$ at $a=1$. If an invertible
bounded operator commuting with $\rho$ conjugates $T$ to $aT$ for some
$a\ne1$ on the circle, then $D=0$. This is the operator form of the
vanishing argument in §2.9, applied also after height twists.
