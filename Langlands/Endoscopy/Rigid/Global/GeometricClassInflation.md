# Descent of a change of cochain in geometric idèle classes

Let $E/F$ be finite Galois in an algebraic closure, with group $G$ and
restriction $\rho:\Gamma_F\to G$. Write $C_E$ for the idèle class group,
$C$ for the geometric idèle classes in `GeometricClassCriterion` and $j$
for `upClass E`. For $w:G\times G\to C_E$, `IsClassCoboundary` means that
there is a cochain $a:G\to C_E$ satisfying
$$
 w(s,t)=a(s)\,s(a(t))/a(st).
$$
`descend_class_change` proves this condition for any $w$ normalized on both
axes for which $j(w(\rho g,\rho h))$ is the coboundary of a locally constant
$z:\Gamma_F\to C$. It needs no separate cocycle assumption on $w$.
This is the cochain form of injectivity of inflation in degree two, derived
from vanishing in degree one and descent of fixed points. It allows testing
the character obstruction over an individual splitting field.

## Vanishing on open subgroups

`exists_class_coboundary` treats a locally constant function on $\Gamma_F$
which is crossed on an open subgroup $H$. Its value at the identity is one.
The Krull topology gives a finite Galois extension $L/F$ whose fixing
subgroup lies in $H$ and on which the function is one. The crossed law
makes the function constant on fibres of restriction inside $H$. Applying
the same law with a fixing automorphism on the left shows each value is
fixed by the fixing subgroup. By `exists_upClass` and `upClass_injective`,
the values therefore descend uniquely to $C_L$.

Let $K$ be the fixed field in $L$ of the image of $H$. The descended
function on $\operatorname{Gal}(L/K)$ is crossed by `upClass_equivariant`.
The finite vanishing theorem `RelativeWeilGroup.exists_eq_div_of_cocycle`
supplies a principal cochain, which maps back to the given one on $H$.
This adapts the finite descent argument of `GeometricIdeleHilbert90` to
classes, using `GeometricClassDescent` for the invariant values.

## Descent in degree two

For $H=\ker\rho$, normalization of $w$ makes $z$ crossed on $H$. Divide
$z$ by the principal cochain $g\mapsto g(c)/c$ obtained above. This
preserves the coboundary and gives a cochain $b$ equal to one on $H$.
Right normalization gives $b(gn)=b(g)$ for $n\in H$. Left normalization
then gives $n(b(g))=b(ng)=b(g)$, since $ng$ and $g$ have the same image
in $G$. Choose representatives of $G$ and descend their values by
`exists_upClass`. Their images under $j$ recover $b$ on all of $\Gamma_F$.
Equivariance and injectivity of $j$ give the required equation over $E$.
