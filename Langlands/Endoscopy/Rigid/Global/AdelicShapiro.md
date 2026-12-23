# The adelic comparison class of local two-cocycles

Kaletha, *Global rigid inner forms*, §3.5, pp. 37 and 39–40, constructs
an adelic class from the local rigid classes. `AdelicShapiro.adelicClass`
takes a family $c_v$ of continuous normalized two-cocycles with values in
$u_v(\overline{F_v})$ and a tower $S$. It returns a class in
`AdelicComplex.H2` for the two-term resolution along $S$. The construction
works for arbitrary such representatives. It does not impose the local
invariant condition or construct a global class with the specified image.

## Construction on cocycles

The local Galois action on each discrete level is continuous. For a
representative of a point, intersect the open subgroup of the level with
the finitely many open stabilizers of the values of the representative.
This fixes the point. Projection to each level gives continuity of the
action on the inverse limit.

Choose continuous normalized retractions $s_v$ for the decomposition maps.
`family` applies the degree-two Shapiro formula of Appendix B to $c_v$ at
each place. `cocycle` assembles these functions into a continuous normalized
cocycle with values in the geometric adelic band. Continuity follows from
joint continuity of the Shapiro formula and `InducedBand.continuous_assemble`.
In the coordinate at $(i,v,t,\phi)$ the cocycle is given by applying
`localValue` to the Shapiro formula evaluated at $t$. This homomorphism
localizes the point, projects to $i$, and evaluates $\phi$. The action
on the coordinates is right translation in $t$, so the cocycle identity
follows from `ShapiroSection.two_cocycle`. Restricting both arguments to
the decomposition group and evaluating at $t=1$ recovers the localized
local cocycle (`restrict_cocycle`).

## Independence

`sections_congr` assembles the continuous comparison one-cochains
`ShapiroSection.change` for two choices of retractions. Their differential
relates the adelic cocycles by `change_spec`, checked on every coordinate.
`adelicClass` uses `decompositionSection` as the choice of retractions.
`adelicClass_congr` uses `ShapiroSection.oneCochain` and `two_congr` in the
same coordinates for the change $c_v(d,e)b_v(de)=b_v(d)(d\cdot b_v(e))c'_v(d,e)$
by continuous local one-cochains $b_v$. In both cases `AdelicComplex.ofBand_congr`
maps the assembled comparison into a compatible change of representatives
in the inverse limit complex.
