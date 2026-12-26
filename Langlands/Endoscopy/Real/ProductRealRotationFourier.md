# Finite inversion for real rotation classes

Fix the signs $z$ of the reference plane chart. Let $S_z$ be the assignments of signs with the same number of positive planes as $z$. These assignments index the [real classes of a strongly regular geometric rotation orbit](ProductRealFullOrbit.md). Write $D$ for the dual signs modulo scalar signs and $\chi_r$ for the [character of the relative sign class](ProductRealRotationPairing.md) indexed by $r\in S_z$.

`rotationDualEquiv` takes a sign vector to the ratios of its first $m$ entries to its last entry. Padding by a last entry of one gives surjectivity, and exactly the constant signs map to one. Consequently $|D|=2^m$, including $m=0$.

## Orthogonality

The characters $\chi_r$ are their own inverses since every element of $D$ is. For $r\ne q$, injectivity of the labels shows that $\chi_r\chi_q$ is nontrivial. Translating the sum by an element where this character is nontrivial forces the sum to vanish. Thus `rotationLabel_orthogonality` gives

$$
\sum_{t\in D}\chi_r(t)\chi_q(t)=2^m\,\mathbf 1_{r=q}.
$$

## Inversion

For complex values $f$ indexed by $S_z$, `rotationTransform` and `rotationTransform_inversion` give

$$
T(f)(t)=\sum_{r\in S_z}\chi_r(t)f(r),\qquad
f(r)=2^{-m}\sum_{t\in D}\chi_r(t)T(f)(t).
$$

The proof interchanges the finite sums and applies row orthogonality. The identity coordinate is the unweighted sum. Inversion gives injectivity, so $f$ is constant with value $c$ precisely when $T(f)(t)=c\sum_{r\in S_z}\chi_r(t)$ for every $t$. This argument only uses the allowed rows of the character table. It requires neither surjectivity onto all characters of $D$ nor a group structure on $S_z$.
