# Measured slices from a simultaneous coefficient system

This is an assembly step in the derivation of Arthur, *A stable trace
formula II*, §1, pp. 11–13, (1.4), from the ordinary part of *A stable
trace formula I*, §2, pp. 27–30, (2.4)–(2.6). It uses the orbital ratios
of I, §1, pp. 18–19, (1.4).

Fix a `SystemSlice` at a bounded representative and `RawFamilies` for the
same resolved coefficient system. `RawInputs` collects the following
hypotheses at that representative.

* The induced levels on the distinguished component are hyperspecial
  outside the given finite set.
* Local unipotent points admit finite systems of representatives up to
  conjugacy on the descendant, for every finite set of places.
* Every normalized local unipotent lift on the distinguished component is
  transportable by the local lifts of the centralizer.
* The raw descendant function satisfies `RawConjugation` and, with the
  ambient raw function, `OrdinaryDescent` on the admissible Jordan products
  meeting the level condition. The latter includes matching of the two
  ordinary orbital integrals on tests with matching regular germs.

`exists_ratios` uses the raw projection and the unipotent class and
ratio results to obtain a measure on each pure rational representative.
Normalize using the induced hyperspecial levels and the inherited
character. Transportability then allows a single ratio to be used on each
local component-group orbit of labels that meets these representatives.

`measured` uses these measures, the induced levels on the distinguished
component and the original system levels on every other component. The
raw function is the one from the specified simultaneous family. Projection
at the modified levels follows from `SystemSlice.projection`. The transport
and rational invariance hypotheses now imply preservation of all normalized
rows. The ordinary formula gives the raw comparison after changing measures
via `OrdinaryDescent.comparison`.

`completeRowsOfRaw` applies this construction on each supported rational
fibre and invokes `SystemSlice.completeRows`. The construction assumes the
ambient label admissible, the character trivial on bounded subgroups outside
the finite set and ambient levels hyperspecial there and containing the
integral levels almost everywhere. It also takes the indicated component
ratio, unipotent boundedness, outside conjugacy, projection, ratio and class
statements as inputs. Its output is complete rows for the given sum and
ambient raw function. No assertion of the ordinary input formula or the
existence of the underlying coefficient system is made here.
