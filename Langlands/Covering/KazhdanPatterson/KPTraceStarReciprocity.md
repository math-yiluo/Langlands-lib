# Reciprocity of the elliptic star signs

For the adelic comparison one needs local representatives of the rational lift of $x^n$ whose finite coordinates are the twisted star images of $x$. The even-degree sign involves symbols over an extension field as well as over the ground field. This module derives the requisite product formula from quadratic Hilbert reciprocity over both fields.

For number fields $L/K$, `kpTracePlaceBelow` takes the contraction of a finite prime or the restriction of an infinite place. Given $a,d\in L^\times$ and $R\in K^\times$, `kpTraceFieldSign` at $v$ is

$$
  \left(\prod_{w\mid v}(a,d)_w\right)(-1,R)_v.
$$

`kpTraceFieldSign_reciprocity` proves finite multiplicative support and product one by grouping the signs on $L$ using `kpTraceQuadraticSign_group` and multiplying by the signs on $K$. At finite places the fiber is identified with `FinitePlacesAbove`. Above a complex place all extensions are complex since a real place restricts to a real one. Hence all the symbols there are trivial.

When $x^n$ is regular elliptic, `kpTraceStarFamily_of_elliptic` constructs a family as in `kpTraceStarFamily` with extra coefficient one at every complex place. In odd degree this uses the constant family one. In even degree, $x$ is regular and commutes with $x^n$, so `kpTrace_elliptic_of_commute` makes its characteristic polynomial $P$ irreducible. Use $L=K[X]/(P)$ with generator $a$, $d=(-1)^rP(-a)/(2a)$ and root-sum discriminant $R$ of $x$. The three entries are nonzero by `kpStarSignNonvanishing`. `kpTraceStarFamily_of_even` uses `kpTraceCompletedStarSign` to identify the finite signs, maps the signs into the $n$-th roots of unity and applies `kpTrace_exists_star_family` with the product formula. This establishes compatibility of the local representatives with the rational lift. It makes no assertion about transfer of archimedean orbital integrals.
