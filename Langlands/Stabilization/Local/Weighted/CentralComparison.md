# Comparing the expansions along the split centre

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
III.7.4, pp. 404–405, compares the expansions of II.3.2 and II.3.9 on
translates of a transferred distribution. `CentralPair` records the inputs
at the point where the two expansions can be subtracted, for one geometric
distribution $v$ over a semisimple support $O$. The comparison makes sense
whenever these inputs are available, without a choice of preimage of $v$
under transfer.

## Translates and induction

`CentralChart` maps a split torus to rational central points of the Levi,
fixed by the twisting automorphism. For each parameter $a$ the measures
needed by `CentralTranslation` are part of the data. `translated` takes
the transpose of the resulting map on invariant tests. Away from the walls
$\alpha(a)=1$ for the finite set $S$ of nonzero characters, sufficiently near
one, the entire translated fibre must lie in `equisingularSupport`. This
submodule is the sum of `sourceOver` for the rational equisingular classes.

`ComparisonDomain` selects the rows for which induction is asserted.
`ComparisonAssertion` requires II.1.16(i) on those rows. A `MiddleTerm`
provides rows satisfying this selection at a strictly larger Levi inside the
same ambient space, and a common function of $a$ with values in geometric
distributions there. It packages the induced intermediate coefficients
after their identification. The finite indexing allows several summands
for the same intermediate Levi or no summands at all.

## What an expansion specifies

The ambient logarithmic terms are indexed by the integral lattices $J$
spanned by $n$ independent characters of $S$, where $n>0$ is supplied as the
relative rank. The distinguished lattice belongs to this set and contains
every character of $S$. Write $V_O$ for `sourceOver M O`. For the supplied
`DescentLaws`, `restriction` pairs an ambient invariant test $f$ with $v$
by evaluating $v$ on `L.constant laws f`. Thus the annihilator $A$ consists
of distributions in $V_O$ killed by induction. `Coefficients` gives a tensor
in $U_J\otimes(V_O/A)$ for every lattice, with only the indicated finite
set used in the sum. `term` tests a tensor at $f$, leaving its scalar germ.

`Develops` asks, for each $f$, for a representative $g$ equivalent to the
translated integral $a\mapsto W(av)(f)$ with a power saving on the domains
of II.3.1. The chart supplies a nonnegative radius tending to zero bounded
near one by a constant times the coordinate radius. The germ of $g$ near
one modulo Haar-null sets must be the sum of the constant $W(v)(f)$,
an intermediate germ $b(f)$ and all tested ambient coefficients. This
formulation keeps the estimates on representatives separate from equalities
of almost everywhere defined germs.

`CentralPair` requires these expansions for the invariant and endoscopic
rows, using the corresponding intermediate integrals. Its `lower` field
requires agreement of all ambient coefficients except the greatest, the
input from the reduction via III.7.1 in the source. `comparisonGenerators`
collects the underlying distributions that admit such a pair. The definitions
impose no assertion that all geometric distributions admit a pair.
