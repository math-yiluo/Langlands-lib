# Group and Lie actions on principal parts

Let $E$ denote the complementary vector of a hyperplane, $F=i(x)$ the lowering vector from `RootString`, and $A$ the coinduced module. Given a `WeightDenominator` for $F$, the module `laurent` is the localization $B=A[F^{-1}]$ of `VoganLocalizedPair` with the denominator expressed in hyperplane coordinates. The canonical map $A\to B$ intertwines the actions, and $F$ acts by the invertible localization operator. Assume the ambient Lie algebra is finite-dimensional.

For finite-dimensional coefficients $W$, set $z_n(v)=F^{-n-1}j(v)$ with $j$ the zeroth axis. The inverse weight character $\chi$ of $F$ gives
$$
k z_n(v)=\chi(k)^{n+1} z_n(kv).
$$
For $a$ in the hyperplane Lie algebra with $[F,i(a)]=cF$ and $[E,i(a)]=dE$, the action is
$$
i(a)z_n(v)=z_n(av+(n+1)cv).
$$
The first formula uses the localization action and equivariance of the zeroth axis. The second starts from `act_weight` on that axis, then commutes $F$ through $i(a)$ and uses injectivity of $F$ on $B$ at each induction step. By `fraction_induction` in `VoganRankOneResidue`, these formulas give the character twist and additive shift for the residue on all of $B$.

Assume also $[F,i(H)]=2F$. The identity $FE=EF-i(H)$, the weight formula at $H$, and $Ej=0$ imply inductively that $E z_n(v)$ lies in the image of $z_{n+1}$. This gives `residue_raise`, since all higher poles have zero residue and regular fractions are stable under $E$. The calculations are internal consequences of the localized commutator and the indicated brackets.
