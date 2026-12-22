# Product orbit equations and localization fibres

This is the passage from (3.5.1) to (3.5.9)–(3.5.11) in Arthur,
*The Endoscopic Classification of Representations*, §3.5, pp. 161–162.
`HeckeProductRowsStatement` uses `HeckeLocalStatement` at each place
and `HeckeFamilyProductStatement` with `PlaceTestsStatement` to assemble
the tests. It applies to `FamilySystem.PositiveExpansion`, where the
global characters are traces of integrated irreducible representations.

## Local and global tests

For a localization \(K\), \(S\) contains the infinite places and \(U\)
indexes the global data used with the fixed outside unit. At each
\(v\in S\) a map sends \(U\) to the set of local endoscopic data.
It may identify several global data and need not exhaust the local set.
The local expansions supply the character and orbit indices. Their
local coefficients play no role here. `active` specifies the global
indices unramified outside \(S\), and `label` localizes them to tuples
of local representation indices.

`Inputs` retains the local expansion, section and interpolation hypotheses
of `HeckeLocal`. The endoscopy programme supplies the product formulas of
`HeckeFamilyProduct` and the two identities relating local orbital rows
to their restrictions to global regular indices. In particular, the map
on source tests is common to all coordinates at a place. `bounds` asks
that bounds on the local factors give a uniform family bound on assembled
products. The trace formula inputs `tensor` and `ramified` identify the
actual global characters on those products with the products of the
localized characters on the active set and with zero elsewhere.

## Isolation and regrouping

The global expansion is assumed bounded by Hecke type, with pointwise
finite support of its weighted terms. The latter is also a conclusion
of `HeckePositiveStatement` under its leading orbit sums premise.
For a tuple of orbits \(o\) and a tuple of representation indices \(d\),
write \(a_o(d)=\prod_{v\in S}a_{o_v}(d_v)\), with the entries from
`HeckeLocal`. `ProductRows` asserts unique assembly for every tuple of
local compatible families. It also asserts finite support and simultaneous
realization by one assembled family of the weighted contributions

\[
 l \longmapsto
 \begin{cases}
 c_l a_o(\operatorname{label}(l)) & l\text{ active},\\
 0 & \text{otherwise}.
 \end{cases}
\]

The same family realizes the unweighted entries on any prescribed finite
list of active indices, even at zero coefficients. If the global weighted
sum vanishes on all compatible families, the sum of the contributions at
each \(o\) vanishes.

Under local triangularity, `Grouped` gives finite support of the nonzero
coefficients on each localization fibre and nonnegativity of their sum
\(c_S(d)\). This sum vanishes precisely when all coefficients in the
fibre vanish. For an assembled tuple \(X\) with global family \(Y\),
the sum of \(c_S(d)\prod_v\chi_{d_v}(X_v)\) over \(d\) equals the global
weighted sum at \(Y\). The sum of \(c_S(d)a_o(d)\) equals the sum of
the contributions above. Both equalities are stated using `HasSum`.
Expanding the finite local entries accounts for the multiplicities
of (3.5.10) in the orbit equations (3.5.11).
