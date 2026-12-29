# Arithmetic comparisons at the representative flags

Arthur, *A stable trace formula I*, §8, pp. 104–106, compares weighted
and endoscopic expressions at the added places in (8.1)–(8.2). This
module specializes the ordinary part of the recursion in
`StableFlagIntegrals` to an arithmetic datum at one added place.
It also treats a product omitted because the datum ramifies there.

## Measured comparison

At a source index, `sourceLevi` selects the ambient group for the
unweighted term or the given proper Levi for a weighted term.
`ArithmeticComparison` uses its central data and the enlarged set
$S=V\cup\{q\}$ with $q\notin V$. It requires an arithmetic model, a
class in that model, a bijection of the ordinary classes, comparison
of the transfer distributions on spanning finite Hecke tests, and
comparison of individual weighted orbital integrals.

The two applications of `factor_at` use the conjugacy measure statement,
the raw families, and membership of the ambient case and its proper
Levis. For a ramified datum, `omitted` transports the class, bijection
and both equalities together along the equality of the model place set
with the singleton. `omittedIntegral` then gives the ramified integral
witness. The unramified weighted identity has empty scope in this case.

For a principal datum `OrdinaryAt` specifies the full subgroup and
identity semisimple element, together with the trivial-datum label
of the stable entry. `ordinary_at` uses the label, the recovered
transfer factors and the orbital comparison in `AddedModel.ordinary`.
The subgroup and element specify the normalization of the input.

## From ordinary to stable

`ArithmeticAt` distinguishes the unweighted case with no other
extensions from the weighted case parametrized by `StableParameters`.
In the latter, the parameter must match the entry in the recursion
and the integrals must be those of this parametrization. An ordinary
comparison is required on its quasi-split unramified branch.
`row_at` inserts the preceding ordinary result on this branch.

`flagRow` treats flags of an auxiliary and residual flags of the
original group by applying `row_at` at their respective levels.
`IdentityFamily.stableFlags` obtains the needed memberships from the
original data at these cases. With the matching under the finite
action as input, this gives `ProductIntegrals.StableFlags` for the
same positions and extension indexing as in `GlobalExtensionRows`.
