# The rational Lie parameter of a centralizer diagram

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.3,
p. 151, associates to $Y$ a stable class in the Lie algebra of the
barred endoscopic group and a central element in the barred ambient Lie algebra.

`DiagramLieData` records the pinned groups over $F$ and the integral
comparisons for the diagram. The vertices $m,a,h,b,g$ represent
$M'_\epsilon$, its simply connected derived cover, $\bar H$, its
simply connected derived cover and $\bar G$, respectively.
The two maps from the covers are actual morphisms of group schemes.
The data include the root table, the ambient torus maps, semisimplicity
of the two covering data and the comparisons of Galois actions up to
Weyl elements in `DiagramTransport`.

The argument takes place in characteristic zero over $F$ with
algebraic closure $K$. Given a rational Lie element $Y$ of $m$ in a
regular geometric toral class, `IsParameter` specifies a pair
$(\mathcal C,X_Z^*)$ using the inverse torus comparison of §5.3 (1).
For a representative with coordinates $(x,y)$, write
\[
             u=s(x),\qquad (v,w)=z(y).
\]
The set $\mathcal C$ is the rational locus of the class in $h$ with
coordinates $(u,v)$, and $X_Z^*$ is rational central in $g$ with
coordinate $w$. The relation quantifies over the splitting and the
representative. Thus uniqueness in `DiagramLieParameterStatement`
applies across both choices for the given diagram.

Assuming $b$ quasi-split, the statement asserts existence of the
diagram isogeny and splitting and existence and uniqueness of this pair.
The class $\mathcal C$ is nonempty and the same pair works for all
rational elements geometrically conjugate to $Y$. Every regular toral
representative of $Y$ has source coordinates. For each such choice,
each diagram isogeny and each splitting, `Realizes` gives
\[
 Y=df_1(Y_{\rm SC})+Y_Z,\qquad
 d f_2(\bar Y_{\rm SC})+\bar Y_Z\in\mathcal C .
\]
The central terms have coordinates $y,v$. The covering elements have
the toral classes of $x,u$, with evaluation of $u$ equal to
`toralTransport` of the evaluation of $x$. This is the direction of
the nonstandard correspondence in §3.7, p. 140.

The formulation derives from the transfer of invariant Weyl orbits
in Waldspurger, *Endoscopie tordue*, manuscript §1.7, pp. 13–14,
and the splitting and recombination in §3.8, p. 36. The point on $h$
is regular for $h$. Testing its image against the additional ambient
roots uses the strong regularity of the original group element and
is outside this statement.
