# Matching full fixer actions at non-tame root values

Consider two charts over framed nonarchimedean local fields with common
finite residue field \(k\) of characteristic \(p\) and respective tame
gradings. Suppose they are normalized by the same words and realize
the same transport \(t\). Assume `WaldspurgerGood N p` and
`Module.finrank ℤ D.X ≤ N`. Let \(v\) be a position for \(t\) where at
least one root value has denominator divisible by \(p\).

For arbitrary chart coordinates and each element \(g\) of the first
full fixer, `NonTameImageStatement` asks for an element of the second
full fixer whose action has the same output leading terms on equal input
leading terms at every rational depth. The element must work for all
depths at once. The two local fields may lie in independent universes.

The proof of `nonTameImage` applies `nonTameImage_of_support` from
`FacetWildComparison`. In each field universe it uses `nonTameSupport`
and obtains surjectivity of the full fixer reduction at the origin by
applying `originSurjective_of_parameters` to
`OriginFibre.tameParametersStatement`.

The support theorem gives, for each element, a single
relation controlling the nonzero blocks on all Lie grades. The
comparison chooses a nearby position \(w\) with tame root values
whose displacement is constant on each pair of related blocks, for
all such relations at once. Applied to \(g\) and its inverse this
shows that \(g\) fixes \(w\).

At \(w\) the two geometric reductions have the same image, the full
fixed point group of a common standard grading. Surjectivity supplies
one lift of the image of \(g\) in the second fixer at \(w\).
Equivariance gives equality on every grade there. The nearby lattice
comparison places this same lift in the second fixer at \(v\), and
`Wild.transfer` recovers equality in the given coordinates at \(v\)
by projection to the blocks of equal displacement. This derived
argument uses the full groups throughout, including their disconnected
actions.
