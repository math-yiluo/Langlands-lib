# Reindexing by linear parameters

`HeckeExhaustionStatement` gives a conditional form of Arthur, *The Endoscopic Classification of Representations*, pp. 146–147, Corollaries 3.4.2 and 3.4.3, equations (3.4.2)–(3.4.4), and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, p. 98, Corollaries 4.3.7 and 4.3.8, equations (4.3.27)–(4.3.29). Both implications use injectivity of the map from linear parameters to global Hecke classes. The standard transfer of the simple datum determines which class on the linear group is attached to an ordinary isotypic part.

## The discrete Hilbert space

Assume the partition by radius and transferred Hecke class, and `HeckeSimple.Exhaustive`. The partition covers the full discrete spectrum of the canonical right regular representation and has no nonempty part at a negative radius. Exhaustion excludes the nonnegative pairs outside the simultaneous image of the parameter labels.

`Decomposition` says that the closed space over each excluded pair is zero and every isotypic part belongs to the fibre of a unique parameter. The summand for a parameter is the closed sum of all the parts in its fibre. These summands are invariant, pairwise orthogonal and have closed span the discrete subspace. Pulling them back to this subspace gives a Hilbert direct sum by the inclusion maps. The series of orthogonal projections of each discrete vector converges unconditionally to that vector. A label may have zero summand.

## Invariant and stable forms

Here the input is `HeckeSimple.Supported`, together with the indicated Hecke statements and a `ProperSystem` at any nonnegative radius. The latter supplies the class expansions of the two forms `O.I` and `O.L`. The contributions are their components over the transferred class of a parameter, evaluated at its own radius, as in `HeckeParameter.form`.

`ParameterExpansion` asserts that on symmetric tests these contributions have unconditional sum the corresponding form, indexed by parameters of the given radius. For each Hecke bound a finite set of parameters suffices simultaneously for every test satisfying that bound. This finiteness clause applies even before restricting to symmetric tests, since the grouped class expansions have the uniform support bound and the class map is injective. The restriction to symmetric tests enters when dropping the classes outside the parameter image from the sum.
