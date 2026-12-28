# Cartan representatives and parameter orbits

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2, p. 428 uses the inverse action of the twist on the Weyl orbit of an infinitesimal character. `CartanTwistRepresentativeStatement` isolates the algebra needed to compute this action on a chosen Cartan and compare it with translation by the differential of a character.

Let $L$ be a finite dimensional complex Lie algebra, $H$ a split Cartan in the sense of `IsSplitCartan`, and $Z$ the center of its ambient enveloping algebra $U(L)$. For a complex Lie automorphism $E$ of $L$ let $\zeta=U(E)|_Z$. A linear automorphism $T$ of $H$ satisfies `IsCartanRepresentative H ζ T` if it is the restriction of some Lie automorphism $F$ of $L$ with $U(F)|_Z=\zeta$. Such a representative exists, by transporting $E(H)$ back to $H$ through adjoint exponentials, which act trivially on the center.

For an algebra character $\chi$ of $Z$, write $P(\chi)$ for `parameterSet H χ`, the set of its Harish-Chandra parameters. For **every** such representative, pullback $\Lambda\mapsto\Lambda\circ T$ takes $P(\chi)$ onto $P(\chi\circ\zeta)$. This describes the inverse action on the dual without selecting a positive system.

Suppose a linear form $\eta$ on $L$ vanishes on brackets. If even one $\Lambda\in P(\chi)$ has $\Lambda+\eta|_H\in P(\chi\circ\zeta)$, then
$$
 P(\chi)+\eta|_H=P(\chi\circ\zeta).
$$
Indeed the normalized coroots are brackets, so the Weyl group fixes $\eta|_H$. The single comparison therefore extends to both entire Weyl orbits. The existence of that comparison in the representation setting is addressed by `TwistedInfinitesimalCharacterStatement`.
