# Outer classes at the line Levi in split dimension four

Take the form with Gram matrix `form F` having ones on the antidiagonal.
The line Levi has blocks of sizes 1, 2, 1. Its element `point a u` acts
by $a$ and $a^{-1}$ on the two lines and by the reflection
$\left(\begin{smallmatrix}0&u\\u^{-1}&0\end{smallmatrix}\right)$
on the middle hyperbolic plane. `point_form` and `point_det` give the
isometry and determinant $-1$ by direct matrix calculation. Thus in
characteristic zero this element lies on the outside component.

`blocks_of_intertwines` tests the separation condition of
[LocalPrincipalStrict](LocalPrincipalStrict.md) for this proper Levi.
For $a^2,b^2\ne1$ and $a\ne b^{-1}$ every intertwiner of two such
points is block diagonal, in the sense of `Blocks`. Squaring separates
the outer lines from the middle plane. The original equation separates
the lines from one another, including when $a=-b^{-1}$. `centralizer`
specializes to $a=b$ and $u=v$. This step requires no norm condition.

## Rational classes

`torus z r` is diagonal with entries $z,r,r^{-1},z^{-1}$. Its determinant
is one and it preserves the form. The first coordinate acts by central
translation on the Levi, replacing $a$ by $za$. Conjugation by the second
coordinate replaces $v$ by $r^2 v$.

For a block diagonal isometry intertwining the points, `levi_class`
shows in characteristic zero that $a=b$ and $u=r^2v$ for some $r\in F^\times$.
Indeed $g_{00}g_{33}=1$ forces equality of the line scalars. The middle
columns give $2g_{11}g_{21}=0$ and $g_{21}g_{12}+g_{11}g_{22}=1$.
If $g_{11}=0$, the intertwining equation gives the square factor with
$r=g_{12}/v$. If $g_{21}=0$, it gives $r=g_{11}$. This necessity works
for either determinant. The diagonal conjugator above proves sufficiency
already for determinant one, as used in `class_iff`.

## Powers of one central element

For a normed field, choose a unit $z$ with $\lVert z\rVert<1$ and a real
bound $B$. Eventually $\lVert z\rVert^n B<1$. Thus at every such power,
for **all** $a,b$ of norm at most $B$ and arbitrary $u,v$, the translated
points satisfy the separation hypotheses. By `deep_transporters` the full
ambient matrix intertwining equation at these translates is equivalent
to the original equation together with `Blocks g`. Indeed, once the blocks
are known, multiplication by the inverse central translate cancels the
power. In particular this identifies the entire centralizer by taking
identical points. In characteristic zero `deep_class_iff` gives the exact
rational conjugacy criterion under the determinant-one isometries for the
translated points, even if the initial points do not satisfy separation.

These are internal matrix calculations for the chamber step in the
Levi comparison motivated by Hiraga, *On functoriality of Zelevinski
involutions*, §§5–6. The power bound imposes no condition on the
reflection parameter. The calculation concerns rational transporters and
does not choose measures or prove a transfer-factor identity.
