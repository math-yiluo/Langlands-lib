# Selection of the rational series throughout the coefficient system

This is a construction of the pairs of series in `UnipotentSystemExpansion`.
It uses the indexing of the unipotent distribution in J. Arthur, *A
measure on the unipotent variety*, Theorem 8.1, p. 1269 and the extension
to number fields on p. 1273, together with the raw invariants in *A stable
trace formula I. General expansions*, §2, (2.4) and (2.6).

## Finiteness at a finite set of places

For every $v\in S$ assume that there are finitely many tagged conjugacy
classes of rational unipotent elements at $v$. Choose a rational
representative of each tagged class at $S$. Record its global component
and the tuple of its classes at single places. This map is injective.
Equality of the component tags allows comparison inside a single group,
and conjugators at the singleton sets assemble into a conjugator in the
full product. The codomain is finite since there are finitely many global
components. The separate component tag covers even $S=\varnothing$.
`finite_rationalUnipotentLabels` uses no approximation theorem.

## The series at the two levels

`RawSource` gives a kernel presentation for the central torus, all
infinite places in the level set, hyperspecial levels away from it,
containment of the integral levels almost everywhere and triviality of
the character on bounded elements outside. It requires the given raw
invariants to project at the admissible elliptic unipotent labels in
the sense of `RawInvariant.Projection`.

`RawFamilies` supplies these inputs and singleton finiteness at every
place for each case in a resolved coefficient system. `exists_series`
uses `UnipotentRawLiftsStatement` with the finite indexing by the tagged
classes themselves. This selects measured representatives with semisimple
part one. `selected` verifies the original levels, coefficient function,
identity indexing and `FromInvariant`. The elliptic support input follows
from the resolved system.

For each enlargement of cases in the system, `pair` combines the selected
series using `UnipotentFactorizationStatement` and
`UnipotentRestrictionStatement`, with any prescribed nonzero relative
scales. `pairs` does this for all proper Levis and the ambient group.
`projections` gives precisely the original and enlarged `FromInvariant`
inputs to `enlargementOfIntegrals` for this choice of series. The named
Lean statements are hypotheses. The ordinary weighted integrals and the
splitting formula with these series are separate inputs.
