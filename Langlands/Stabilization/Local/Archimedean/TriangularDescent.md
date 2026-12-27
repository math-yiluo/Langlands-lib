# Simultaneous descent for a triangular system of Levi maps

This is the finite linear algebra in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.5.14, printed pp. 1084–1085. It uses the subtractions of IX.5.9, 5.11 and 5.13 (1), the comparison in the proof of IX.5.12, p. 1082 (2), and the reduction in IX.5.13 (5), p. 1084. All maps are complex linear in fixed measure coordinates.

Use a finite partially ordered set of Levi indices. Write $T_G$ for the test space, $Q_G$ for its orbital quotient, $[f]$ for the class and $s_G$ for `CompactSystem.representative`. Put $c_{LG}=C.cφ\,L\,G$. For a family $F_G:T_G\to W$, `rationalTheta C F` is the test recursion

$$R_G(F)f=F_G f-\sum_{L<G}R_L(F)s_L(c_{LG}f).$$

No descent is needed to form it. Let $e_G:T_G\to\prod_L T_L$ be the coordinate inclusion. `compactColumn` is $x_G(f)=R_G(e)f$. Write $[F](x)=\sum_L F_L(x_L)$ for `rowValue`. The first conclusion of `TriangularDescentStatement` is the common formula

$$R_G(F)f=[F](x_G(f)).$$

Thus a relation on entire families of ordinary leading terms can be applied to the subtracted terms by substituting a single family of tests.

## Inputs to the induction

Take two arrays $\psi_{MG},\phi_{MG}:T_G\to V_M$ and maps $j_M:Q_M\to V_M$. In IX.5.14 these model rational and ordinary constant terms and the inclusion of compact classes into almost compact classes. Extend Levi arrays by zero outside the order. The statement requires this explicitly for $\psi$ and requires $\psi_{MM}f=j_M[f]$.

For every $M$ and every family of tests $x$ assume

* if $[\psi_L](x)=0$ for all $L>M$, then $[\phi_M](x)=[\psi_M](x)$,
* if $[\phi_L](x)=0$ for all $L>M$, then $[\phi_M](x)\in\operatorname{im}j_M$.

The first implication follows by summing IX.5.12 (2) on $x_G$ and collecting the maps $\theta^{rat,L}_M$ on the proper upper terms. The second is the compactness input. In the intended application it uses the expression of the weighted sum in terms of ordinary constant terms, compact orbital support of the sum and detection of compact classes. Imposing it for arbitrary families isolates this geometric argument from the recursion.

For $R<M<G$, `ProperThetaDescent` assumes

$$D_{MR}R_G(\psi_M)f
 =\sum_{L<G}d_R^G(M,L)R_L(\psi_R)(g_{RMGL}f).$$

At nonzero coefficients the test maps $g_{RMGL}$ must send the orbital kernel into the orbital kernel. Here $D$ models proper constant terms and $g$ models the parabolic test maps on p. 1085. The restriction to $L<G$ reflects the vanishing of the transverse coefficient for $L=G$ when $R<M$. The statement takes the maps, coefficients and identity as inputs.

Finally $B_{Mi}$ are linear forms on compact classes. For $M<G$ assume that when all the rows $R_L(\psi_M)$ for $L<G$ agree on tests with the quotient recursion, each compact value $R_G(\psi_M)f=j_M q$ satisfies $B_{Mi}q=0$ for every $i$. This is the form of elliptic cancellation used on p. 1085, with $i$ indexing elliptic representations and heights and the shift equal to zero. Assume also separation in the form

$$\big(\forall R<M,\ D_{MR}j_Mq=0\big)
\quad\text{and}\quad\big(\forall i,\ B_{Mi}q=0\big)
\quad\Longrightarrow\quad j_M q=0.$$

## Conclusions

Both $R_G(\psi_M)$ and $R_G(\phi_M)$ annihilate the orbital kernel. The same holds for $R_G(F)$ whenever $[F]$ vanishes on the joint kernel of all $[\phi_M]$. In particular this last implication provides the algebraic step for the third assertion of IX.5.14 when the leading weighted row satisfies that joint kernel condition. This general lemma neither defines weighted values nor establishes the geometric or spectral hypotheses.
