# Direct image along a section of places

Kaletha, *Global rigid inner forms*, §3.7, Lemma 3.7.1 (p. 45), extends a
divisor by zero along a section $s$ of the projection on places. This
module proves the underlying algebraic result for a map $s:X\to X'$ of
sets with actions of a common group $\Gamma$. It uses the presentation
of `PlaceDivisors`. In the application, the action on the smaller set can
be pulled back along the projection of Galois groups.

Write $K$ for the kernel of the action on the larger coefficient group.
`SameFiber x z` means that $x$ and $z$ are in the same $K$-orbit.
`RespectsAction s` requires $\sigma s(x)$ and $s(\sigma x)$ to be in
the same $K$-orbit. In addition, $s$ must take chosen positions into
chosen positions. Direct image sums coefficients over fibers, so for an
injection this is exactly extension by zero. The total is preserved, and
at a position outside the chosen set every contribution is in the smaller
group. This proves preservation of the numerator.

For a coefficient $y$ in the smaller group, moving $[x]y$ in a $K$-orbit
preserves its class by the fixed-coefficient relation. Consequently the
direct image of $d_\sigma(x,y)$ has class $d_\sigma(s(x),y)$, so both
families of relations are preserved. This gives `shriek` on the quotient.
`shriek_eq` proves independence for maps agreeing on the chosen set and
taking each position to the same $K$-orbit. The chosen positions may carry
coefficients outside the smaller group, which explains why agreement there
is imposed. The map respects identities and composition. `shriekTor`
restricts it to torsion by applying the same annihilator after mapping.
