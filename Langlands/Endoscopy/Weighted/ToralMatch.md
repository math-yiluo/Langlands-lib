# Toral matching over an unramified extension

Let $P$ be an unramified stage with upper field $K$ over $F$. Use its
identification $j$ of the separable closures to pull a toral vector $Y$
over the upper closure back to $j^{-1}Y$. For a lower vector $X$,
`ToralMatch` at $n$ asks that every character value of $j^{-1}Y-X$
have lower valuation at least $n$ and every root value of $X$ have lower
valuation strictly less than $n$.

This implies regularity of $Y$ and equality of individual root valuations
when both are measured in the lower closure. The jet inequality remains
valid at any smaller natural depth. A `ParameterRestriction` takes every
root of the smaller datum to an ambient root, so the same match holds
after composing the two vectors with its character identification.

The purpose of the strict root bound is to compare the Galois actions on
centralizer characters. Assume that divisors of the ambient Weyl group
order have valuation zero and that the upper and lower splitting quotients
agree by restriction. For every lower `ToralChart`, `ToralMatch.action`
proves equivariance of $Y$ for the restricted chart action when $Y$
represents a rational upper parameter. If an upper chart is given,
`ToralMatch.chart_eq` identifies its lattice action with the restricted
one directly.

Indeed, for an upper Galois element $\tau$ let $r$ be the common pinned
lattice automorphism. The lower chart supplies a Levi Weyl correction $a$.
An upper correction $w$ is supplied either by the chart or by equality of
the orbit with its Galois transform, evaluated at $wr\chi$. Pulling the
latter equation back through $j$ gives the same change of values as for
$X$, namely the restriction of $\tau$. Since this automorphism preserves
the lower valuation, `RootJetDepth.twist` gives $a=w$. This comparison
allows the vector to vary while using the original action on characters.
