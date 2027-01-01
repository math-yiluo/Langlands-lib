# Local conjugation into a subgroup

This is a derived lemma for the finite conjugacy support condition of
Mœglin–Waldspurger, vol. 1, I.5.2, p. 121. It supplies the local hypothesis
of `PreconnectedCover.finite_conjugacy` when an invariant complement is
available.

Let $A$ be a complete real normed algebra, $H$ a subgroup of its units
and $L$ a real submodule of $A$. A `LieProjection H L` is a continuous
real-linear projection $P$ onto $L$ with kernel stable under conjugation
by $H$. Assume also `IsExpLieAlgebra H L`. For any $a\in H$ and all
$u$ sufficiently close to the identity in the units, `local_conj` says
that if $uau^{-1}\in H$, then $uau^{-1}=gag^{-1}$ for some $g\in H$.

The proof uses the coordinates
$$
  C(z)=\exp(Pz)\exp(z-Pz).
$$
Their strict derivative at zero is the identity, so `inj_coords` gives
injectivity on a neighborhood of zero. Suppose first that $v$ is small
and $Pv=0$. Write $w=ava^{-1}$, which also has $Pw=0$. If conjugation
by $\exp(v)$ sends $a$ into $H$, then
$c=\exp(v)\exp(-w)$ belongs to $H$. The local inverse of the exponential
gives a small $y$ with $\exp(y)=c$. The exponential Lie algebra condition
implies $y\in L$. Thus $C(y+w)=C(v)$, so $y+w=v$ and applying $P$ gives
$y=0$. This proves `transverse`, since $c=1$.

Finally `ClosedSubgroup.map_exp_mul_exp` lets us write a nearby unit
as $g\exp(v)$ with $g=\exp(Pz)\in H$ and $v=z-Pz$ sufficiently small.
Removing conjugation by $g$ reduces the claim to `transverse`.
