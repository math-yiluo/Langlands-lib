# Ambient spectral types from a Levi

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.4, p. 461, pass from the spectral type of an elliptic representation on a Levi to the ambient orbit it generates. `LeviSpectralTypeStatement` constructs this map using the shifted orbit description of IV.1.2, p. 428.

Let $M$ be the common real cocharacter space. Let $P$ be a finite crystallographic root pairing on it and $\theta$ an automorphism preserving the signs of roots for a regular linear functional. Suppose every reflection of the Levi pairing $Q$ is a reflection of $P$ on $M$, and its automorphism $\tau$ acts on $M$ as $\theta$ does. Assume the shifts $\kappa$ and $\kappa_L$ are invariant under the respective ordinary Weyl groups and their difference is fixed by the twist.

The map is a `PW.Levi.ParameterMap` from the Levi fixed forms to the ambient fixed forms. Its injection of fixed Weyl groups preserves the action on $M$. Its identification of the two spaces satisfies
$$
 \kappa+q(y)=\kappa_L+y.
$$
Thus both sets of coordinates describe the same affine point. The identification is equivariant because the difference of shifts is invariant under the Levi Weyl group. The induced map `q.orbit` on spectral types has finite fibres by finiteness of the ambient Weyl group.

Suppose $C$ realizes a split Cartan in $Q$ coordinates, and the character $\chi$ has Levi type $s$ in the sense of `SpectralCartan.HasType` with shift $\kappa_L$. For **every** Harish-Chandra parameter $\Lambda$ of $\chi$ and ambient fixed form $y$,
$$
 [y]=q.\mathrm{orbit}(s)\quad\Longleftrightarrow\quad
 \kappa+y\in W(P)\cdot C.\mathrm{coords}(\Lambda).
$$
Indeed a point representing $s$ comes from a parameter of $\chi$, and all these parameters lie in one ordinary Levi orbit. The ambient shifted intersection criterion then identifies its ambient type. This gives the orbit comparison used in `InfinitesimalBlocks.Labels`. It assumes the reflection and twist compatibilities on the common cocharacter space.
