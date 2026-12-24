# Proof of the affine pullback on the grade of a leading centralizer

`leadingTestPullback` proves [`LeadingTestStatement`](LeadingTest.md). The
statement page cites the places in Waldspurger's work where this calculation
is used; the Lean proof follows the outline given there.

Fix the data of the statement: the residual group $M$ acting on the ambient
grade, the additive map $\tau$, the element $Z$ of the smaller grade, the
test $\varphi$ invariant under $M$, the coordinates $f$ and $b$, the compact
realization $U$ of the residual action, the morphism $j:H\to G$, the point
$n\in G(F)$ with `GradeEmbedding f b j n τ`, the lift $z$ of $Z$ fixed by
$H(F)$, and $b_0$, $h\in H(F)$, $k_0\in U.K$. Put

$$ X=\operatorname{Ad}((j(h)n k_0)^{-1})\,dj(z+b_0),\qquad Y=\operatorname{Ad}(h^{-1})b_0. $$

## Rewriting $X$

The adjoint action of a rational point on the rational Lie algebra is
`GroupScheme.adjoint` of its coefficient point, a linear map, so it is
additive. Since $z$ is fixed by $H(F)$,

$$ \operatorname{Ad}(h^{-1})(z+b_0)=z+Y. $$

`GeometricLie.target_smul` says $dj(\operatorname{Ad}(m)x)=\operatorname{Ad}(j(m))\,dj(x)$,
and $j$ on rational points is a group homomorphism, so
$\operatorname{Ad}(j(h)^{-1})\,dj(z+b_0)=dj(z+Y)$. Expanding
$(j(h)nk_0)^{-1}=k_0^{-1}n^{-1}j(h)^{-1}$ gives

$$ X=\operatorname{Ad}(k_0^{-1})W,\qquad W=\operatorname{Ad}(n^{-1})\,dj(z+Y). $$

## Lattice membership

`Compact.stable` applied to $k_0$ and to $k_0^{-1}$ shows that
$\operatorname{Ad}(k_0^{-1})V$ lies in the ambient lattice $f.\mathrm{lattice}(v,d)$
exactly when $V$ does. `GradeEmbedding.lattice` then turns membership of $W$
into membership of $z+Y$ in $b.\mathrm{lattice}(w,d)$. Since $z$ lies in that
additive subgroup, `AddSubgroup.add_mem_cancel_left` reduces this to
$Y\in b.\mathrm{lattice}(w,d)$. This is the first conjunct.

## Values

If $Y$ is outside the smaller lattice, then $X$ is outside the ambient lattice
by the equivalence just proved, and both dependent conditionals are zero.

Otherwise write $\bar Y$ for the reduction `b.reduce` of $Y$ and view $W$ as
a point of the ambient lattice. As points of the ambient lattice,
$X=\operatorname{Ad}(g^{-1})W$ with $g=k_0\in U.K$. `Compact.equivariant`
gives

$$ \rho_f(X)=\mathrm{red}(g^{-1})\cdot\rho_f(W), $$

where $\rho_f$ is `f.reduce`, and the invariance of $\varphi$ removes the
factor $\mathrm{red}(g^{-1})\in M$. Additivity of `b.leading` and the
hypothesis that $z$ reduces to $Z$ give

$$ b.\mathrm{leading}(z+Y)=Z+\bar Y $$

in the smaller grade. `GradeEmbedding.leading`, applied to $z+Y$ and
$a=Z+\bar Y$, therefore gives $\rho_f(W)=\tau(Z+\bar Y)$; equality in the
ambient grade is equality of the underlying values. Hence

$$ \varphi(\rho_f(X))=\varphi(\tau(Z+\bar Y))=\texttt{leadingTest}\ \tau\ Z\ \varphi\ (\bar Y), $$

the last step being the definition of `leadingTest`. The theorem uses no
axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
