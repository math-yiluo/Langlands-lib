# Weighted characters on marked rotations

Let $z$ give the real plane signs in a chart of degree $s.\mathrm{NO}=2(m+1)$. A marking $r$ belongs to `RotationSigns z`. For a chamber $C$ with weights $k_j$, a move $a$, and $f:\mathrm{RotationSigns}(z)\to\mathbb C$, `Chamber.markedAlternant` is

$$
 A_a(f,r,t)=\sum_{b\in\mathrm{ParityMoves}(a)}
 f(b^*r)\,\mathrm{sgn}(\sigma_b)\prod_j (b\cdot t)_j^{k_j}.
$$

Here $b^*r$ is `reorderSigns` and $b\cdot t$ is `act`. The function $f=1$ gives the [parity alternant](ProductRealAlternant.md). If $p$ inverts an even number of coordinates, reindexing by `moveSubstitution p` carries the parity coset onto itself. The pullback of signs composes in the same order as substitution into a monomial. Thus $A_a(f,p^*r,p\cdot t)=\mathrm{sgn}(\sigma_p)A_a(f,r,t)$. Division by the type D denominator $D(t)$ cancels this sign (`markedQuotient_act`).

## Values on a marked real class

Assume `R.IsConnectedRealPoints`, a compact Cartan with `PreconnectedSpace`, a positive system $P$, independent frame forms, and a Haar measure on `R.zeroGroup`. Use a [rotation model](ProductRealRotationModel.md) and a complexification of the fixed chart. Suppose an orthogonal section matches a discrete real sum and the exponent of $a$ in $C$ belongs to `OrientedSpectrum`. Write $S$ for the [bijection of oriented classes with signs](ProductRealRotationSpectrum.md) and $q$ for `identityComponentCartanNumeratorSign P P hc`.

For a list of circle coordinates $t$ with $D(t)\ne0$, let $\delta$ admit a mark $r$ at that list. At any Cartan lift $h$ of its real special orthogonal conjugacy class, `weightedCharacter_of_rotationLift` gives

$$
 \sum_\pi f(S(\pi))\Theta_\pi(h)=q\,A_a(f,r,t)/D(t).
$$

First take the frame coordinates of a regular Cartan point and the original marking $z$. Expand the numerator by `exponentWeights_spec` and reindex the oriented exponents by the parity coset. At the exponent of $b$, `exponentWeights_eq` and `spectralSigns_placementClass` give the weight $f(b^*z)$ times the [absolute coefficient](ProductRealAbsolute.md). The latter is $q\,\mathrm{sgn}(\sigma_b)$ by `parameterSign_exponent` in even degree. Evaluating the weight monomial gives `orientedSum_eq_markedAlternant`. The common cover factor cancels against the Weyl denominator. For the general lift, [real matching](ProductRealFrameRepresentatives.md) gives an even move taking the frame coordinates to $t$ and the signs to $r$. Apply `markedQuotient_act`.

## Transform over rational classes

For `StrongRotation` coordinates, `RotationSection.transform_marked` identifies the section transform with `rotationTransform` of $r\mapsto q A_a(f,r,t)/D(t)$. This follows by reindexing the rational classes by their signs and applying the lift formula at each entry of the section. Thus the transform is independent of the chosen section for every $f$. The result concerns the specified oriented classes and assumes the group comparison. It makes no identification with a normalized Langlands packet.
