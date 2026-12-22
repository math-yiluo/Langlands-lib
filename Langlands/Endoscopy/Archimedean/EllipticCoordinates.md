# Elliptic Paley–Wiener functions in normalized coordinates

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2, p. 429, writes elliptic parameters as imaginary twists of parameters at trivial split central character. IV.1.4, p. 433, imposes four conditions on the elliptic Paley–Wiener functions. This formulation concerns the family of twists of the normalized lifts from `EllipticParameter`. The assertion that these twists exhaust all elliptic parameters is separate.

## Coordinates

`EllipticZero` is the subtype of normalized lifts. An `EllipticSection` chooses representatives $p_i$ up to conjugacy and the action of the circle. `Values` records a complex number $\varphi(p,a,z)$ at the lift $(ap)_z$, for every normalized lift $p$, every phase $a$ and every imaginary parameter $z$. Keeping all presentations lets us express invariance explicitly.

The section and a nonnegative size function give `PW.Data` with one common parameter dimension and size $d(p_i)$ on row $i$. For the application in IV.1.4 one takes the norm of the infinitesimal character. The coordinate statement holds for every size function and does not construct that character.

## The four conditions

`EllipticSection.Conditions` requires

1. equal values for conjugate twisted lifts,
2. $\varphi(p,a,z)=a\varphi(p,1,z)$,
3. an entire extension in the imaginary increment $t$ of $\varphi(p,a,z+t)$ for every $p,a,z$,
4. a family $F$ in the uniform Paley–Wiener space of IV.1.3 whose restriction to the imaginary axis on row $i$ is $\varphi(p_i,1,\cdot)$.

Condition 3 uses addition of parameters in the presentation, corresponding to the twist law up to conjugacy. The third condition is imposed even away from the chosen representatives.

## Statement and topology

`EllipticCoordinatesStatement` asserts existence of a section. For any section and height giving split coordinates, the conditions are equivalent to the existence of a unique Paley–Wiener family $F$ satisfying `Matches`, namely
\[
 p\sim b p_i\quad\Longrightarrow\quad\varphi(p,a,z)=ba\,F_i(z).
\]
Here $\sim$ denotes conjugacy of the lifts.

`graph` consists of pairs $(F,\varphi)$ satisfying this formula. It carries the subspace topology of the product of the locally convex inductive limit on the entire families and the pointwise topology on the values. `HasCoordinates` asserts that projection to $F$ has a continuous linear inverse and gives a linear homeomorphism. Uniqueness of $F$ identifies the graph with the functions satisfying the four conditions. The statement concerns the elliptic factor before summation over Levis or passage to Weyl invariants.
