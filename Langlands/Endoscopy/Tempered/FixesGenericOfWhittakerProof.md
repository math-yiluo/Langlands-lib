# A preserved Whittaker functional fixes each generic summand

`Langlands.Endoscopy.Tempered.fixesGenericOfWhittaker` proves
`FixesGenericOfWhittakerStatement`. This is the linear algebra step in the
generic action argument of Appendix D.2 described in the statement. The
one-dimensionality of the ambient Whittaker space when nonzero and the
existence of a preserved nonzero functional are hypotheses.

Fix a generic occurrence $(b,i)$. Write $R=R_b$, $T=T_b$ and let $e_j,p_j$
be the inclusions and projections of the splitting of $R$. Choose a nonzero
$(U,\chi)$-functional $\ell$ on the summand $V_i$. The intertwiner
$$E=T e_i-e_i\colon V_i\longrightarrow R$$
measures the difference we want to show is zero.

Suppose $E$ had an equivariant left inverse $p$. Pulling $\ell$ back along
$p$ by `Whittaker.functionalsComap` gives a functional $\varphi$ on $R$
with $\varphi E=\ell$. In particular $\varphi\ne0$, so both hypotheses
apply at $b$. Take a nonzero $\Omega$ with $\Omega T=\Omega$. Since the
functionals on $R$ form a line, $\varphi=c\Omega$ for some $c$. Thus
$$\ell=\varphi E=c(\Omega T e_i-\Omega e_i)=0,$$
a contradiction.

For each $j$, the map $p_jE$ intertwines irreducible representations. By
`Representation.IsIrreducible.bijective_or_eq_zero`, if it were nonzero
it would be bijective. Then $(p_jE)^{-1}p_j$ would be an equivariant left
inverse of $E$. Hence every component vanishes, and `Splitting.total` gives
$Ey=\sum_j e_j(p_jEy)=0$ for every $y\in V_i$. This proves $Te_i=e_i$,
including when the splitting allows repeated isomorphism classes.
