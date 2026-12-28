# Product integration on split source height fibres

Arthur, *A stable trace formula III*, §4, proof of Lemma 4.3(a),
pp. 54–56, integrates at fixed total height on p. 56. The following
calculation uses the split coordinates of `SourceFibre` and `HeightFibre`.

At total height $w$, let $x$ run over the quotient of the valuation
lattice by the heights of the subgroup. Let $j$ run over the finite
support of the discrete away weights $c$. Write $k$ for the continuous
kernel coordinate with its locally finite, s-finite Borel measure $m$.
The pair $(x,j)$ has counting measure, with measurable singletons.
For trace coefficients $a(x)$, total height maps $z,p$ and the smooth
compactly supported away factor $f$, `SourceFibre.integrand` is
$$
 a(x)c(j) f(w-z(x)-p(j),k).
$$

`integrable_split_fibre` treats general countably many coefficients
with summable absolute values. The projection of the topological
support of $f$ onto the kernel coordinate is compact and contains the
support of every section in $k$. The uniform bound for $|f|$ times
the indicator of this compact set is integrable. After multiplying by
the absolute values of the coefficients and summing, the product
integrability criterion applies.

`SourceFibre.sheets_countable` uses discreteness of the valuation
lattice in a second countable space, surjectivity onto the quotient
and finiteness of the other support. If $a$ is rapidly decreasing,
`SourceFibre.integrable` uses its zeroth absolute moment to check the
summability condition. `integral_eq_value` applies Fubini, converts the
counting integral to an absolutely convergent sum, groups by $x$ and
extends the inner sum by zero. The result is `SourceFibre.value`, so
`integral_schwartz` follows from `SourceFibre.schwartz`.

The splitting and measure normalization are part of the input. The
calculation does not construct an adelic disintegration.
