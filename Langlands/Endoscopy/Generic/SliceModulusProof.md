# Proof of the slice modulus calculation

`sliceModulus` proves `SliceModulusStatement`. The motivation is Varma,
*On descent and the generic packet conjecture*, proof of Proposition 4.8(a),
§4.3, pp. 130–131, especially the comparison of top forms in (4.6).
Here the linear maps act on $(M\times T)\times T$ for proper normed spaces
$M,T$ with their Borel structures. We compute the additive Haar characters
of these maps directly, taking $C$ to be a continuous linear equivalence
of $M$ and $D$ a continuous linear endomorphism of $T$.

$$
 A((x,y),z)=((x,z),y+Dz),\qquad B((x,y),z)=((Cx,y),z).
$$

The map $A$ exchanges the two copies of $T$, negates the last coordinate,
then replaces that coordinate $w$ by $Dz-w$, where $z$ is the new middle
coordinate. Each operation is a continuous linear involution. Multiplicativity
of the additive Haar character shows that its value on each involution
squares to one. Since the character is nonnegative, that value is one.

For $B$, the proof uses product Haar measure. For any continuous linear
automorphism $C$, multiplication by $\Delta(C)$ restores the original
measure after pushing forward by $C$. Taking the product with a Haar measure
on an additional space gives the same identity for $C\times\mathrm{id}$.
The Haar scalar factor formula identifies its character with $\Delta(C)$.
Apply this argument once for each copy of $T$. Thus $\Delta(A)=1$ and
$\Delta(B)=\Delta(C)$, with $\Delta$ measuring the scaling of volumes
of images.
