# The outside-level condition on rational unipotents

The levels in Arthur, *A stable trace formula II. Global descent formulas*,
§1, (1.4) and (1.5), enter the restriction on representatives in
*A stable trace formula I. General expansions*, §2, (2.6). This module
applies the unipotent outside-level criterion to the pure rational
representatives of `UnipotentIndices`.

`AdelicLevels K` means that for every adelic point $a$, its component
$a_v$ belongs to $K_v$ at almost all places. This follows for the
integral levels from the restricted product description. The property
passes to the levels pulled back along a global descendant inclusion
$\iota$ with any adelic conjugator $g$. Indeed, apply the property in
the ambient group to $g\iota(a)g^{-1}$ and use `mem_levels`.

`UnipotentIndices.meets` assumes such levels on one component, hyperspecial
outside $S$, inclusion of the infinite places in $S$, a distribution basis,
finite local unipotent representative sets for every finite set of places,
and the two inputs `UnipotentBoundedStatement` and
`UnipotentOutsideStatement`. It gives an adelic conjugator taking the
chosen unipotent representative into the prescribed levels outside $S$.
To apply the latter input, take the finite exceptional set for the
rational point considered as an adele. Unipotence at each exceptional
place follows by localization. A hyperspecial subgroup is open because
integral points of the reductive model are open and the coefficient-point
identification is a homeomorphism. This supplies the open subgroup
hypothesis at every exceptional place outside $S$.
