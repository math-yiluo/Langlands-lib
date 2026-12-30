# Shifting a regular dilation to an orbital row

Let $X$ be a finite-dimensional space over a nonarchimedean local field
$F$, with the module topology, and $A$ a measured orbital row on $X$.
Let $d+r=\dim_F X$. Write $R_d(u)$ for [regular dilation](../Tempered/GermDilationStatement.md)
by $u\in F^\times$ and $q(u)=|u|_F^{-2r}$, with absolute value the Haar
modulus on $F$. For $s\in F^\times$, $n\in\mathbb N$ and a test $\varphi$,
put $\varphi'=R_d(s^{-n})\varphi$.

`RayShiftStatement` gives the following identities simultaneously for
every $t\in F^\times$.

$$
 R_d(ts^n)\varphi'=R_d(t)\varphi,\qquad
 q(ts^n) A(\varphi')=q(t) A.\mathrm{ray}(d,s,n)(\varphi).
$$

The [ray](../Tempered/RegularRayStatement.md) uses the test
$x\mapsto \varphi(s^{2n}x)$ and multiplies the row by $|s|_F^{dn}$.
The identities follow from multiplying the square scales and their
normalizing powers. In particular, the shifted test depends on the
chosen ray index but is independent of the chart scale $t$. This allows
a comparison using an eventual formula for each fixed test, as in
[the signed transfer row](SignedRayRows.md).
