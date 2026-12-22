# Twists on unitary normalizer lifts

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2, pp. 428–429, uses an imaginary twist of elliptic parameters. The lift formula comes from Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2, §§2.8–2.9, pp. 40–42. The construction below uses the right multiplier in the two actions on p. 40, hence the factor $\omega(g^{-1})$ for conjugation as explained in `NormalizerLift`.

## Definition

In `Langlands.Endoscopy.Archimedean`, `PW.imaginary n` is the additive subgroup of the complexified dual with all coordinates purely imaginary. A `Height` has real group and torsor values. Consequently the real part of the bilinear pairing of an imaginary parameter $z$ with either height vanishes, so its exponential has modulus one.

More generally write $(\chi,c)$ for a `Multiplier` from $\omega$ to $\omega'$, and assume $|c(\gamma)|=1$ everywhere. For a `NormalizerLift` with subgroup $M$, representation $\sigma$, point $\gamma$ and operator $A$, `modify` replaces $\sigma$ by $(\chi|_M)\sigma$ and $A$ by $c(\gamma)A$. The new operator is unitary. Comparing the left and right transformations of $c$ at $\gamma x=\operatorname{Ad}_\gamma(x)\gamma$ gives
\[
 \chi(\operatorname{Ad}_\gamma x)\omega(x)=\omega'(x)\chi(x),
\]
which gives the intertwining law for the modified pair. `NormalizerLift.twist` specializes this construction to $\chi(x)=\exp\langle z,H(x)\rangle$ and $c(\gamma)=\exp\langle z,H(\gamma)\rangle$ with $z$ imaginary. The more general operation also accommodates the character change of MW IV.1.6, p. 438, when the modifying character is unitary.

## Statement

`LiftTwistStatement` asserts that modification preserves and reflects conjugacy, commutes with multiplication by a phase and preserves and reflects essentiality. It includes the zero and addition laws up to conjugacy for imaginary twists. These are consequences of the two transformation laws of the multiplier and the exponential addition formula. The statement concerns lifts before imposing the discrete series and regularity requirements. It does not identify their induced representations or establish invariance of a reflection subgroup.
