# The weighted sum of the pole and torus contributions

This derives a formula for the base sum in the valuation-one case of
Halleck-Dubé, Lemma 16.21, pp. 159–160. Use an unramified exceptional pair
with pole coordinates. Write $o$ for the distinguished class and $q$ for
the base residue cardinality. For any complex class weight $\chi$,
`torusWeight` sums $\chi(c)$ over the classes admitting a fixed torus
representative. There is at most one such class by
`torusSupport_subsingleton`, so exhibiting a representative suffices to
evaluate the sum.

For $c\ne o$, a torus representative implies support and hence a single
orbit by `count_of_ne`. Conversely, `torus_of_ne` gives a torus
representative for every such supported class. For $o$,
`count_with_torus` adds the pole contribution $n$ to the same torus
indicator. Summing this pointwise description in `baseCount_eq` gives
\[
  \operatorname{baseCount}(\chi)=\operatorname{torusWeight}(\chi)+\chi(o)n,
\]
where $n=q-1$ in the square case and $n=q+1$ in the nonsquare case.

Suppose $\chi(o)=1$. In the square case the identity gives a torus
representative in $o$, and `sum_square` gives $1+(q-1)=q$. In the
nonsquare case `sum_nonsquare` assumes a class with a torus representative
and weight $-1$, and obtains $-1+(q+1)=q$.
