# Spectral types on the shifted fixed space

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2, p. 428 identifies the intersection of an ordinary infinitesimal character orbit with an affine subspace. IV.3.4, p. 461 uses the resulting orbit as a spectral type. `TwistedSpectralOrbitStatement` isolates the root theoretic assertion and gives the converse criterion as well.

Let $P$ be a finite crystallographic root pairing over the reals with roots in $M$. For the intended application these are the coroots in the cocharacter space. A regular real form $f$ determines the positive system. The twist $\theta$ is an automorphism of the pairing preserving that system. A complex parameter is written as a real linear form $M\to\mathbb C$, equivalently a complex linear form on the complexification. Thus $\theta^{-1}$ on parameters acts by precomposition with $\theta$ on $M$.

Write $\omega$ for the infinitesimal parameter of the character, and $\delta$ for a chosen Weyl-invariant shift satisfying $\delta\circ\theta=\delta+\omega$. The construction of this shift and the representation theoretic origin of the orbit equation are outside this statement. `FixedForm` consists of the forms $y$ fixed by precomposition with $\theta$. They parametrize the affine space by $y\mapsto\delta+y$. `fixedWeyl` is the subgroup $W^\theta$ commuting with $\theta$. It acts by inverse precomposition, which also describes the action in the affine space because the shift is invariant. `SpectralType` is the orbit quotient for this action and `typeOf` is the quotient map.

Two fixed forms have the same type exactly when their shifted parameters are in the same ordinary Weyl orbit (`InOrbit`). For every parameter $x$, the equation
$$
 x\circ\theta=x\circ w+\omega \quad\text{for some } w\in W
$$
holds if and only if there is a unique spectral type $T$ such that, for every fixed form $y$,
$$
 [y]=T \quad\Longleftrightarrow\quad \delta+y\in W x.
$$
Each type has a representative, so this includes nonemptiness of the intersection. The equation on $x$ expresses stability of the ordinary orbit after subtracting the shift. The converse follows by evaluating at a representative of $T$ and using that $\theta$ normalizes $W$.
