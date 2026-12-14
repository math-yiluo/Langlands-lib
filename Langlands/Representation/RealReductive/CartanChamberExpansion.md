# Continuing an interior numerator to the split side of a facet

This derives the split-side expansion for a wall comparison in the argument of Knapp, *Representation Theory of Semisimple Groups* (1986), pp. 434–436 and 462. Assume the zero group is the whole group and the Cartan is theta stable. `HasRegularCartanNumerators` requires local expansions with the same exponent family at all regular elements fixing that Cartan pointwise.

Take a numerator germ at the original split displacement $d$ from $k$, written in coordinates based at $k$. Choose a generic compact displacement $K$ so small that the formula still holds as a germ at $K+d$. The affine image of the open fixed chamber under $Y\mapsto K+Y$ is preconnected and consists of regular positions. Thus the original formula continues throughout this image.

At a defining facet point $Z$, let $b=k\exp(K+Z)$ be a rank-one wall point. The expansion holds near $K+Z+sH_α$ for small $s>0$. Moving the base to $b$ multiplies coefficient $i$ by $\exp(\Lambda_i(K+Z))/\exp(\rho(K+Z))$, as follows by expanding the exponentials in the numerator formula. `split_expansion_at_facet` then continues this formula throughout a sufficiently small positive half-chart.
