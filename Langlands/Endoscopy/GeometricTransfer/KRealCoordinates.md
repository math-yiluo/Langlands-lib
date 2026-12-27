# Real sign detection for groups of multiplicative type

This applies the character calculation in `KSignCharacter` to the geometric points of a real group of multiplicative type. Its motivation is the separation of rational classes in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.3 and I.4.13.

For a real affine commutative group scheme $T$ locally of finite type and of multiplicative type, let $L$ be the algebraic closure of $\mathbb R$ and $X=X^*(T_L)$. `RealPhase.realCoordinates` identifies $T(L)$ with $\operatorname{Hom}(X,\mathbb C^\times)$. The equivalence $\mathbb C\simeq L$ used here takes complex conjugation to the image $\sigma$ of $j$ under `MW.realWeilProjection`. Conjugation squares to one, and every automorphism of $L$ over $\mathbb R$ is either the identity or $\sigma$, by the corresponding assertion for $\mathbb C$.

The point coordinates are those of `KGeometricEvaluation`, followed by transport of the values to $\mathbb C^\times$. The inverse action on $X$ gives the endomorphism $\tau$ in the coordinate law
$$
  (\sigma a)(x)=\overline{a(\tau x)}.
$$
The two formulas are `realCoordinates_eval` and `realCoordinates_τ`. Applying `Coordinates.detect` proves `real_detect`. For every nonidentity class of locally constant first cohomology there exists an anti-invariant geometric character on which the phase of the cocycle at $\sigma$ is $-1$. This includes groups with torsion in $X$. Realizing the resulting signs by transfer factors is a separate issue.
