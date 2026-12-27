# Geometric representatives of translated semisimple classes

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. I, I.1.8, pp. 11–12, describe semisimple classes using a torus quotient and Weyl orbits. After fixing the origins, the endoscopic torus corresponds to $T/(1-\tau)T$ and its Weyl group acts through the fixed Weyl group on the source side. The source class need not have a rational representative. For the Levi, I.1.7(1) and its continuation on pp. 10–11 give the map of centers. I.3.1(9)–(10), pp. 55–56, describe the Levi as a centralizer of a split torus. The module `ClassMotion` induces the action on stable labels from multiplication on points. These constructions enter the shift argument of II.4.7(5)–II.4.8, pp. 308–309. This module derives the geometric part of `CentralTorusShifts` from explicit data for that description.

## Assumptions

Write $K$ for the field used for geometric points. `ClassTorus` uses group scheme maps $A\xrightarrow{k}T\xrightarrow{j}G$ with $A$ and $T$ commutative. The automorphisms $\theta$ of $G$ and $\tau$ of $T$ must satisfy $\theta\circ j=j\circ\tau$ and $\tau\circ k=k$ as scheme morphisms. Consequently $\theta$ fixes $i=j\circ k$ pointwise. The structure also uses a group scheme map $\xi:T\to U$ with $U$ commutative, a group homomorphism `incl` from $U(K)$ to the acting group $H$ of the target twisted space, and a target origin. It requires that each element of the kernel of $\xi$ on points have the form $r/\tau(r)$. The `orbit` field requires that conjugate target parameters differ by a product of specified automorphisms of $U(K)$. `GeneratorLifts` asks for each such generator to lift to an automorphism of $T$ realized by conjugation by a $\theta$-fixed point fixing $i$ pointwise, with $\xi(v(t))=w(\xi(t))$ on points for the lift $v$ of $w$. These hypotheses isolate the directions needed from the torus quotient, Weyl orbit criterion and normalizer lifts. The formal argument does not require maximality or injectivity of the torus maps.

## Transport

Given $x,y\in T(K)$ with conjugate target parameters, induction on products of generators constructs $n$ and $t$ such that $n j(x)=j(t)n$ and $\xi(t)=\xi(y)$. Both the fixed-point condition on $n$ and the identity on $i$ persist under products. Write $y/t=r/\tau(r)$. Then `conjugator` gives $g=j(r)n$ satisfying
\[
 g j(x)=j(y)\theta(g).
\]
Conjugation by $g$ still fixes $i$, since $T$ is commutative. `intertwine` uses functoriality and multiplication of inner automorphisms to obtain the intertwining of $\operatorname{Int}(j(x))\theta$ and $\operatorname{Int}(j(y))\theta$ as scheme automorphisms. Pullback along this isomorphism preserves the centralizer of $i$.

## Central action

Let $s(c)\in T(K)$ be chosen for each stable class so that the target parameter of $s(c)$ is geometrically conjugate to every point representing $c$. `translated` lifts $c$ through the quotient map of `StableProjection`, applies `CentralMotion` on points and commutes the geometric central multiplier through the conjugation. Thus the parameter for the translated class is conjugate to the parameter obtained by multiplying $s(c)$ by the image of the shift in $T$.

Fix a field embedding $F\to K$ and finite split coordinates on $A$ and $A'$. Suppose the central map $f:A\to A'$ and the map $j':A'\to U$ satisfy $\xi k=j'f$. Assume that the character pullback of $f$ is given by the specified integer matrix and that $j'$ realizes the geometric central action. `ShiftCoordinates.map_point` identifies the target multiplier. `shifted` now gives the required intertwining for **every** parameter. For affine $G$ over $K$ and a finite set containing the coordinates of all relative roots of $i$, `centralTorusShifts` combines this identity with the affine character evaluations. The class representatives, the square, the action on points and the stated structural hypotheses remain inputs. This calculation uses no rational transfer on the source side.
