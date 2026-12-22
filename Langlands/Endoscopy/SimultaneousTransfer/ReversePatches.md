# Reverse transfer near the support of cuspidal rows

This is a local criterion for the cuspidal lifting step in Moeglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, I.4.11(i) and
I.4.12, pp. 95–101. The formulation using a class chart and a closed set
of parameters is derived here.

For a class chart `C` of a local family `Z`, `essentialClosure` is the closure
in the parameter space of the values of regular matching rows whose stable
class avoids the central translates of every relevant and irrelevant proper
restriction. A nonzero evaluation of a cuspidal target forces this avoidance
by `stableEssential_of_ne`. Including limits allows for singular parameters
approached by such rows.

`ReversePatches` requires data only on the intersection of this closed set
with the chart locus. At each such parameter it suffices either to be in the
parameter set of a `RegularRegion` or to have an `OrbitalDescent` for a
regular region with the comparison `Rows` at that parameter. The second
alternative does not require membership in the regular parameter set.

Suppose the parameter space is Hausdorff and zero-dimensional. Assume the
row laws, compatibility and existence of top transfers. For every cuspidal
target and every point of the locus, `ReversePatches.match_near` constructs
a cuspidal source whose transfer agrees on all rows over the locus near
the point.

* In the regular case take sections and prescribe their central row values
  using `RegularBlock.prescribe` with the matching sum, properness of the
  semisimple orbit and orbital interpolation. The support condition in the
  regular region ensures cuspidality. Both families of values are fixed by
  the top symmetries, so `agree` on the sections extends equality to a
  neighborhood.
* With descent data, solve the associated Fourier problem and use the row
  comparison to detect agreement on the locus near the parameter.
* Outside the closure use the zero source. The complement is open and all
  cuspidal target evaluations there vanish by the avoidance implication.

Finally `ReversePatches.germs` chooses a test representative of the source
class. The cuspidality criterion gives vanishing on proper restrictions,
and the transfer identity gives the required row equalities on an open
neighborhood. The result is conditional on the indicated patches and the
top transfer hypotheses.
