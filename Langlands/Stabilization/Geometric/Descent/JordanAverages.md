# Normalized local Jordan orbits on matched tests

Arthur, *A stable trace formula II. Global descent formulas*, §1, pp. 11–12
and 14, specifies the unipotent coordinate of a Jordan label up to the
local component action. The spaces on pp. 16–17 allow nonorbital
unipotent distributions. Here is a linear realization of this ambiguity.

For a rational coordinate $a$ on the chosen descendant component,
`LocalDescendant.invariantAverage` is the linear form
$$
 |O_a|^{-1}\sum_{b\in O_a} b,
$$
where $O_a$ consists of the distinct translates under the local rational
component group. `StableCompatible.localAverage` uses the stable basis
and local stable components, given surjectivity of the projection from
automorphism pairs. The averages are a choice of normalization for the
local forms. They do not divide the coefficient sums in (1.4) or (1.9).

Each factor is nonzero since the orbit contains its initial vector.
Nonvanishing follows from that of the orbit sum. By linear independence,
`orbit_support_eq` recovers the indexing finset from equality of averages.
Conversely equal orbits give equal averages by substitution. Thus each
average determines exactly an orbit.

`AgreesOn M A B` means $A(f)=B(t)$ for every pair of tests related by
$M$. If every descendant test $t$ occurs, two forms agreeing with the
same ambient form coincide by evaluation at a matching $f$. This proves
`invariantAverage_unique` and `localAverage_unique` for any such matching.
The analogous condition on ambient tests gives `AgreesOn.unique_ambient`.
These implications require no assertion of existence of matching tests
or of descent for a given ambient label.
