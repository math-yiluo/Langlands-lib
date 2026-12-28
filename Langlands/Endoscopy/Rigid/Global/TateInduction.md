# Inducing the local comparison in a tower

This is the cochain calculation for the second component of Tate's diagram
in Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, §3.1. Use the projections $P:Q_j\to Q_i$
and $p:D_j\to D_i$ of `TatePlaceProduct` at a base place $v$. Let $I$ be
idèle inclusion and $m=|\ker p|$. `LocalComparison` asks for entries
$z(d,e)$ in the larger idèle group, indexed by $d,e\in D_i$, with two properties.

* Over the chosen lower place, the product of $f(b)z(d,e)$, where $f(b)$
  acts on the idèle and is any representative of $b$ in $\ker P$, equals
  the included smaller local entry.
* The pullback of $z$ by $p$ differs from the $m$-th power of the larger
  local entry by the coboundary of a local cochain $t$.

`compatible_section` chooses a section $s$ upstairs projecting exactly
to the fixed section $S$ downstairs by adjusting representatives as in
`exists_rep`. Consequently its local steps project to those for $S$
(`step_project`). For any fundamental Tate cocycle, `entries_shapiro`
uses the section adjustment and induces the local coboundary to compare
its idèle entries with those induced from the fixed local entries.

In `shapiro_comparison`, induce the pullback of $z$ with $s$. For a lower
coset $a$ lift $S(a)$ to $g$. Translation by $g$ takes the fibre over the
chosen place to that over $a$. On the former fibre $g^{-1}s(gb)$ gives
representatives in $\ker P$. Apply the first property with these
representatives and translate the identity by $g$ to obtain the included
lower induced entry. The second property induces an identity on each
upper coset with cochain `s.induced t`, by the multiplication rule for steps.

`entries_upper` divides this cochain by the $m$-th power of the adjustment
for the upper fundamental cocycle and multiplies over the distinct places
above $a$. `prod_shift` handles the translated cochain factor and
`weighted_eq` identifies the product of powers. `entries` multiplies by
the included lower adjustment. It gives the comparison up to coboundary
for arbitrary fundamental cocycles, assuming the two local properties at
each place in the smaller set and the compatible field tower.
