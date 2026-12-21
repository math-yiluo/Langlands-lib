# Lifting a bracket equation in a prescribed weight

This is the linear projection step for the raising argument of Waldspurger,
*Endoscopie et changement de caractéristique*, Lemmes 2.9.1 and 2.9.2
(pp. 26–27). The result separates the choice of grade and weight of a
solution from the problem of proving ambient surjectivity.

Let an affine group scheme $G$ locally of finite type over a field $k$
carry an action of $\mu_m$ by automorphisms, with $m>0$. Let $j:C\to G$
represent the fixed subgroup, with $C$ smooth and affine, and write
$\iota:C^\circ\to G$ for the composite inclusion. Choose a cocharacter
$\chi$ of $C^\circ$ over $k$. Suppose $X,y\in\operatorname{Lie}(G)(k)$
have the same grade and their weights under $\iota\circ\chi$ are $2$
and $i+2$, respectively, for some integer $i$. Then
`Langlands.Endoscopy.Weighted.GradedNilpotent.grade_bracket_lift` proves
that if $[z,X]=y$ has any solution in $\operatorname{Lie}(G)(k)$, there
is a vector $w\in\operatorname{Lie}(C^\circ)(k)$ of weight $i$ with
$[d\iota(w),X]=y$.

## Proof

Apply `GradeBracketAveraging` to $z$. Its invariant part is a solution
in the image of $dj$. The image of $d\iota$ is the same by
`IdentityComponent.range_targetMapLinear_comp`, so a solution lifts to
$\operatorname{Lie}(C^\circ)(k)$.

The linear map $f(w)=[d\iota(w),X]$ sends weight $n$ to weight $n+2$
by equivariance of the differential and additivity of weights under the
bracket. The source weight spaces span, and the shifted target spaces
are independent since the characters $t\mapsto t^{n+2}$ are distinct.
The auxiliary lemma `homogeneous_lift` puts $y$ in the sum of the image
under $f$ of weight $i$ and the span of all other shifted target spaces.
The second summand of this decomposition also lies in weight $i+2$,
so it vanishes by independence. The first summand supplies $w$.
