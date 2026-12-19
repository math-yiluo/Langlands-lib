# The unramified coordinate and Teichmüller roots

`tameInertiaCriterion` proves
[`TameInertiaCriterionStatement`](TameInertiaCriterion.md). Assume that
$\sigma$ realizes the tame operator $\tau=(\gamma,\zeta)$ in the frame
$B$ and that $g$ agrees with $\sigma$ on the tame field.

**Residues.** Let $x$ be an integer of the inertia fixed field. The first
clause of `TameOperator.Realizes` gives an integer $y$ of the same field
with $\sigma(x)=y$ in the tame field and with the residue of $y$, read in
the coordinates of $B$, equal to $\gamma$ applied to that of $x$. Since
$g$ agrees with $\sigma$ on the image of $x$ under `B.fromUnramified`, also
$g(x)=y$ in the separable closure. This is the first conclusion.

**Inertia forces $\gamma=1$.** If $g$ lies in `separableInertia F`, it
fixes the inertia fixed field pointwise (`mem_inertiaFixedField_iff`), so
$y=x$ above. Every element of $\bar k$ is the image under the frame
isomorphism `B.residue` of the residue of some integer $x$, because both
the residue map and `B.residue` are surjective. Hence $\gamma$ fixes every
element of $\bar k$, that is $\gamma=1$.

**$\gamma=1$ forces inertia.** If $\gamma=1$, injectivity of `B.residue`
shows that $g(x)=y$ has the same residue as $x$ for every integer $x$ of
the inertia fixed field. Let $q$ be the residue cardinality of $F$. By
`mem_separableInertia_of_forall_teichSet` it suffices that $g$ fixes every
root $t$ of $T^{q^m-1}-1$ in the separable closure, for every $m>0$. Such
a root is integral (`mem_integers_of_pow_eq_one`) and lies in the inertia
fixed field (`mem_inertiaFixedField_of_pow_eq_one`). Applying the previous
step to $t$ gives $g(t)=y$ with $y\equiv t$ modulo the maximal ideal of
the inertia fixed field, hence also modulo that of the integers of the
separable closure. Moreover $y^{q^m-1}=g(t^{q^m-1})=1$. The integer
$q^m-1$ is a unit there (`teichOrder_isUnit`), so two roots of
$T^{q^m-1}-1$ in a local ring which are congruent modulo the maximal ideal
are equal (`eq_of_pow_eq_one_of_sub_mem`). Thus $g(t)=t$.
