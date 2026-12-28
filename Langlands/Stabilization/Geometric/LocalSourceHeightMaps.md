# Ordinary and principal stable maps on central character tests

Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 27–39, constructs (3.1) on the parabolic null space and (3.2) on its
unstable part for the quasi-split group. This module proves the construction
from compact local input data, using the ambient height of each argument.
The central tests belong to `G.compactTests`, with the prescribed inverse
character and compact support modulo `G.Z`. The spaces `G.zeroTests T`
and `G.unsZeroTests T S.ambient` use the translated bases and parabolic
labels of `T` as in `LocalSourceSlices`.

`ordinaryValue` applies `projected` to the endoscopic minus invariant
integral. `principalValue` uses the principal stable integral. At each
regular point these are the given compact distributions evaluated at the
slice of the test at the height of its ambient image. On each singular
fibre the analogous formula uses the projected height of its parameter.
General geometric arguments have the sum formula of `projected_apply`.

## Construction

`exists_projected` uses the compact translation law and the inclusion of
central data to get the regular character law. The compact representatives
of the germs for each input height give the germs for `projected`. A
support bound modulo the centre for the corrected regular values gives a
compact bound on the height section by `bound_of_compact`. With separation
and vanishing on the induced regular rows, `exists_cuspidal` gives the two
linear maps of `Realizes`. In particular the first map takes values in the
cuspidal subspace of orbital classes of uniformly smooth central character
tests compact on height fibres. Adding the correction gives the orbital
class of the second map, which is compact modulo the centre. The first
map is determined by the common regular rows and its pairing equals the
prescribed functional on the geometric part of the row dual.

## Local hypotheses and their use

In both applications the compact germ developments at the occupied fibres
and the approach to the equisingular support are inputs. The lower
comparisons are used through the local induction hypotheses and the
developments on prior triplets. The top terms have the alternatives of
`LocalSourceMaps`. At a central translate one supplies the comparisons
outside the parabolic labels, restricted in the principal case to the
nonstable vectors. The compact input satisfies the parabolic restriction by
`zero_slice` or `uns_slice`. Passing this membership to the compact
orbital class gives the central alternative. The descent alternative uses
the given expansions through smaller groups.

* `ordinary_height_map` subtracts the two compact translation laws.
  The compact modification identities give the corrected values as a
  difference of compact variants, bounded by the union of their two
  compact bounds. `OrdinaryDescent.vanish` gives the induced row condition.
* `principal_height_map` uses instability on every slice for the germ
  expansion and on the slice at the ambient image for
  `PrincipalDescent.vanish`. The hypothesis that the stable projection
  in the modification vanishes on such tests removes its lower terms,
  leaving the compact variant as the corrected value.

The compact modification data, identification of the compact weighted
rows, support and covariance laws, descent data and height section are
explicit hypotheses. The family of descents specifies which constant
terms vanish. For full cuspidality one takes the family covering the
proper Levis. The auxiliary endoscopic map (3.2′) has a different target
and is outside these two applications.
