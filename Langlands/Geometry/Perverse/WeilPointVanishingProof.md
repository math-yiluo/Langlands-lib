# Killing the kernel of geometric restriction over a point

`weilPointVanishing` proves `WeilPointVanishingStatement`. Let $S$ be the
constant unit in degree zero, $U$ the derived forgetful functor and $L$
its free left adjoint. The free resolution for the action of Frobenius
in `CategoryTheory.Endofunctor.IsoAlgebra.exists_freeDerivedWeilResolution`
gives a distinguished triangle

$$
B \xrightarrow{d} B \xrightarrow{\epsilon} S \xrightarrow{\delta} B[1],
\qquad B=LUS,
$$

with $\epsilon$ the counit and $d$ natural in $S$.

By `weilPointSections`, the geometric maps underlying maps from $S$ to
$K$ and to $Y=K[-1]$ give Frobenius fixed vectors in degrees zero and
minus one. Both vanish by hypothesis. For the second application, the
shift isomorphism of cohomology sheaves induces an equivalence respecting
Frobenius on sections.

Consider precomposition by $d$ on $\operatorname{Hom}(B,Y)$. Its kernel
consists of maps factoring through $\epsilon$. By naturality of the
counit and vanishing after forgetting, each such map is zero.
To pass from injectivity to surjectivity, `linear_sections` identifies
this additive group, via adjunction, with a finite-dimensional space of
geometric sections. The geometric unit is projective since sections over
the geometric point lift across epimorphisms. Thus taking degree-zero
cohomology computes maps from the geometric unit. Precomposing with a
scalar on the unit acts by that scalar on sections, by naturality of the
single-object and cohomology comparisons and evaluation at one. Since
$d$ commutes with the induced scalar maps on $B$, precomposition by $d$
becomes a linear endomorphism and is surjective.

Finally a map $S\to K$ becomes zero on precomposition with $\epsilon$,
so it factors through $\delta$. The shift adjunction and the surjectivity
just proved make the remaining map $B[1]\to K$ factor through $d[1]$.
The composite of $\delta$ with $d[1]$ is zero in the triangle.
