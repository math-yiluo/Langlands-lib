# Passing local representability through the proper Levi sum

`LeviLocalityLaws` is the induction step for Mœglin–Waldspurger, volume 1, II.1.7(4), p. 199, in the invariant recursion of II.1.6, pp. 197–198. Fix an equisingular point $p$ with a perturbation chart and ambient centralizer model. Assume `TraceFormula.Local.EquisingularSupportStatement`. Write $d_y$ for geometric inputs carried by the rational twisted orbit of $y$ near $p$.

The noninvariant input is a quotient formula. For each compact $f$ and all sufficiently close $y$ there is an integrable density $v$ on $M(F)\backslash G(F)$ such that

$$ J_M^G(d_y,f)=\int v\,d\nu,\qquad v(M(F)g)=c(g)d_y([R_g f]). $$

The measure and coefficient are fixed, and $R_g$ is the conjugated restriction in `LeviSlices`. Assume also that the lower forms extend the indicated compact rows with finite height dependence. These rows satisfy the compact height law at nearby points. For each compact quotient class on each proper intermediate Levi, its evaluation on $d_y$ agrees locally with evaluation by $d_y$ of one Levi test class.

Then there exists a complex linear map $T$ from the ambient invariant test quotient to the source invariant test quotient. For each ambient class $x$ there is a neighborhood $N$ of $p$ on which

$$ I_M^G(\delta,x)=\delta(Tx),\qquad
\delta\in\operatorname{span}_{\mathbb C}\{d_y:y\in N\}. $$

The neighborhood may depend on $x$. The linear choice is algebraic, with no uniqueness or continuity asserted. The measure disintegration for $J$ and local representability in the smaller ambient groups are explicit inputs.
