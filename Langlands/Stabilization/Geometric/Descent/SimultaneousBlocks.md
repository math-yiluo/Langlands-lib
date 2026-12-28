# Simultaneous ordinary Jordan blocks

The choice of distributions for ordinary Jordan decomposition in
Arthur, *A stable trace formula II. Global descent formulas*, §1,
pp. 11–16, must work for the lifts used in the descent sums. The
ambient parts and orbital forms follow *A stable trace formula I.
General expansions*, §§1 and 5. This module gives a compatibility
criterion for using several slices with the same ambient basis.

## The test condition

Each `OrdinarySlice` has its own connected descendant, component,
tests, unipotent basis and germ transport. It includes the extension,
descent and orbital matching inputs of `JordanAssembly` for a specified
part and semisimple class. Fix any set of such slices for the same
ambient data.

`X.Agrees Y` asks for each unipotent label of \(X\) to have a partner
on \(Y\) whose evaluation agrees whenever the two descendant tests
have the prescribed germs for the same ambient test. This directed
condition is equivalent to inclusion of the transported forms of
\(X\) in those of \(Y\). For the forward implication choose the two
descendant tests for each ambient test. For the converse evaluate
equal transported forms on that common ambient test.

`Compatible` requires this condition for every ordered pair in the
same part and over the same ordinary semisimple class. No common
index set of unipotent labels is required.

## A single basis

`compatible_iff` proves equivalence with the existence of one family
of blocks whose assembly realizes the ordinary Jordan basis condition
on every specified slice. Indeed the directed conditions in both
orders give equality of the transported sets. For each occupied block
choose the block constructed from one of its slices. For unoccupied
blocks keep the original vectors. The resulting range over each
specified class is exactly the set of its transported forms.
Conversely, in a realizing basis linear independence and the two
conditions in `BasisOn` identify that range, forcing compatibility.

## Changes of orbit labels

For two slices with equal transported sets, `transition` identifies
their sets of distinct local component orbits by equality of the
corresponding ambient linear forms. `transition_vector` proves this
identity for every orbit. Injectivity of the vector family proves
uniqueness even among functions preserving the forms. Applying this
identity twice gives the composition rule `transition_trans`.
The criterion concerns local distributions and leaves the verification
of compatibility for a particular family of global lifts separate.
