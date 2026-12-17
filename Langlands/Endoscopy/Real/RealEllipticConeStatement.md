# The real tangent space and dilation of a principal section

Adams–Kaletha, [arXiv:2409.13375v1](https://arxiv.org/abs/2409.13375v1), Lemma 3.3.4 and equation (3.1), pass from a nilpotent limit of positive multiples of a real orbit to intersection with a Kostant section. This module studies that direction of their lemma in the type D splitting calculation. Write $f$ for the normalized negative simple sum and $E$ for the raising element of the principal triple. The affine section is $f+\ker(\operatorname{ad} E)$.

`Rational` is the real form defined by entrywise conjugation with the quasi-split permutation of the last axes. `RealEllipticConeStatement` asserts that for $m>0$ and every compatible triple, every real Lie element $T$ has the form

$$T=[X,f]+C,\qquad [E,C]=0$$

with $X,C$ real. This is the linear transversality at the base point used in the local argument. Its origin is the decomposition of a finite dimensional $\mathfrak{sl}_2$ module into the image of the lowering operator and the highest weight lines. Since the two operators are real, a complex decomposition can be averaged with its conjugate. The file states this tangent assertion. The passage to local openness is separate.

`InCone S D` specifies positive scalars $c_n$ tending to zero and real elements $g_n$ such that $c_n D(g_n\cdot T)$ tends to $i$ times the sum of positive simple entries of $T$ for every $T$. Using the inverse real orbit representatives gives the usual coadjoint action convention. `LocalCover S E` asks that all real Lie elements in a matrix neighborhood of $f$ be translates of points of the affine section by real group elements.

`InCone.meets` assumes this local covering property, the Killing trace identity, the matrix realization, torus, actions and principal triple, and $D=\kappa(iW,-)$ with $W$ real. It proves the real coadjoint intersection `EllipticSingular.Meets S D E`. The proof proceeds as follows.

1. Test convergence against the paired matrix units. Dividing by $i\,4m$ gives entrywise convergence of $c_n g_n^{-1}\cdot W$ to $f$. Realness and local covering give $c_n g_n^{-1}\cdot W=q\cdot Z$ for some $n$, real $q$ and section point $Z$.
2. For any positive $c$, evaluate twice the grading cocharacter at $\sqrt c$. The resulting torus point is real because the last coordinate is one and the character values are real. On a component of grade $d$ it acts by $c^d$. In particular it scales $E$ by $c$ and $f$ by $c^{-1}$, and preserves commutation with $E$. Hence it carries $cZ$ into the section.
3. Apply this to $c=c_n^{-1}$ and absorb the torus element into the real translating element. `EllipticSingular.meets_iff` converts the resulting real orbit equation into the coadjoint one. Once convergence to $f$ is given, this direction uses only positivity of the scalars. The limit $c_n\to 0$ records membership in the asymptotic cone.

The proof does not deduce cone membership from genericity and does not require lifting an arbitrary real special orthogonal point to the spin group.
