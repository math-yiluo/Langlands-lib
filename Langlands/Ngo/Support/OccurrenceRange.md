# The occurrence interval and the top ordinary degree

`Langlands.Ngo.Support.amplitude` is the supremum minus the infimum of a set of
integers. Its intended domain is the finite nonempty set of perverse degrees
where a fixed irreducible support occurs in the direct image of the **unshifted**
constant complex. The definition makes no use of any convention for the width
of the empty set.

`OccurrenceRangeStatement` states the numerical deduction in Ngô §7.3. Write
`s`, `z` and `d` for the base dimension, support dimension and relative dimension,
and `δ` for the minimum dimension of the affine part on the support. The inputs are
finiteness and nonemptiness, reflection of the set about `s + d`, the upper
bound `n - z ≤ 2*d` for every occurrence, and the amplitude bound `2*(d - δ)`
from below. All dimensions are treated as integers in this arithmetic statement.

Reflection interchanges the maximum and minimum, so their sum is `2*(s + d)`.
The maximum occurs and is at least `s + d + (d - δ)`. Its corresponding ordinary
degree is at most `2*d`. Comparing gives `s - z ≤ δ`, and equality forces an
occurrence in degree `z + 2*d`. Taking `δ = d` recovers the numerical argument
for the Goresky–MacPherson inequality, since a finite nonempty set has
nonnegative width.

The last conclusion is membership in the same occurrence set. To use this for
local direct factors one still needs the geometric passage from an occurrence
in degree `n` to a summand in ordinary degree `n - z`. For a character summand
one also needs reflection for that particular character.

## Sources

* Ngô, *Le lemme fondamental pour les algèbres de Lie*, printed pp. 115–116,
  proof of Theorem 7.3.1 and deduction of Proposition 7.2.2 from Proposition 7.3.2.
  `ngo-2010-fundamental-lemma-published`, SHA-256
  `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
* Ngô, *Decomposition theorem and abelian fibration*, [N.II.C.2], printed
  pp. 259–260 of *On the Stabilization of the Trace Formula*, vol. 1, especially
  the degree calculation after Proposition 4. `stabilization-trace-formula-2011-vol1`,
  SHA-256 `df17819d08fa315f22eadec970923f62a3301080fbca37739a1a4fd457a8e44e`.
