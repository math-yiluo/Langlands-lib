# Testing a logarithmic tensor modulo the annihilator

The linear algebra here comes from Mœglin and Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, II.3.1–2, printed pp. 279–280.
It isolates the quotient, projection and test pairing in the proof of
uniqueness of $\rho_J^{\tilde G}$. Work over $\mathbb C$.

For a distribution space $D$ and a test space $T$, a linear map
$r:T\to D^*$ records evaluation against restricted tests. In the intended
application $D$ includes the dual Haar line on the Levi and the restriction
to the prescribed semisimple class. The tests include the Haar line on
the ambient group. Thus $r(t)(\gamma)$ evaluates the induced distribution
on $t$. Put

$$
 A_r=\{\gamma\in D:\ \forall t\in T,\ r(t)(\gamma)=0\}.
$$

`testAnnihilator` is $A_r$, the kernel of the transpose pairing.
`evaluateQuotient` identifies $D/A_r$ with the image in $T^*$ by the
first isomorphism theorem. For a vector space $V$, `testCoefficient` is
the linear map

$$
 V\otimes(D/A_r)\longrightarrow\operatorname{Hom}(T,V),\qquad
 u\otimes[\gamma]\longmapsto(t\mapsto r(t)(\gamma)u).
$$

If $A_{r'}\subseteq A_r$, `projectCoefficient` is the identity on $V$
tensored with the quotient projection. In II.3.2(i), $V=U_J$ and the
smaller annihilator comes from $\tilde G_J$.

For $V=U_J$ the values are almost everywhere germs on the split
component. `GermEquivalent S d x y` means that there exist representatives
of $x,y$ with a power-saving difference in the sense of `LogGerm.Equivalent`.
This formulation permits changing a representative on a Haar-null set.
It uses the normalized absolute value $|\varpi|_F=q^{-1}$ and the domains
of `Rigidity`. It makes no pointwise estimate for every possible choice
of representatives.

The test pairing is a variable of this linear algebra construction.
Specialization to the geometric setting requires the actual distribution
and test spaces, induction, and the inclusion of the relevant annihilators.
