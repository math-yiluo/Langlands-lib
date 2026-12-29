# Large auxiliary places in degree one and two

Arthur, *The Endoscopic Classification of Representations*, p. 396,
chooses a large finite set of nonarchimedean places with large residue
fields away from the distinguished place. See also Proposition 7.2.1
and the construction on pp. 398–400. For Mok, *Endoscopic classification
of representations of quasi-split unitary groups*, Proposition 8.3.1(ii)(b)
and its proof on pp. 237–238, the places must be nonsplit and at most
tamely ramified, with sufficiently large residue characteristics.

`LatePlacesStatement` works over any number field $K$ with extension
$E/K$ of degree at most two, both in `Type`. The ordinary case takes
$E=K$. Given a finite place $u$ of $K$, a finite set $S$ of finite
places, a natural number $B$ and a finite nonempty index type $I$,
`Late.Places` provides the following data.

* A nonempty finite set $V$ of finite places of $K$ avoids $u$ and $S$.
  None of the integers from $1$ through $B+2$ belongs to any corresponding
  prime ideal. In particular the residue characteristic is odd and
  greater than $B+2$.
* Each place has a unique place above it in $E$. These upper places are
  distinct, unramified and have completed degree $[E:K]$. Thus in the
  quadratic case the selected places are inert.
* A function `other` assigns an index to each place of $V$. Each index
  is assigned on a subset of size $2^{|I|}$.

The count is a sufficient bound for `PacketTable.SimpleLifts.Places.isolated`
in `LateAssembly`. With the first index fixed, the second index in the
pair is `other`. In degree one this function can be used in
`LateMarksStatement`. The bound comes from the counting argument for
component characters. It is not asserted to be optimal or to be the
specific size used by Arthur or Mok. Isolation in the parameter tables,
local character choices and the realization of cuspidal lifts are
separate conditions.
