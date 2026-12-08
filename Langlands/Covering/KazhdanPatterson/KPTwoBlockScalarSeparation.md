# Scalar separation for two blocks of a covered Levi

`HasKPSeparatedWeakSupport` asks for a weak support of each inducing factor,
with a common positive rank across the supports. At the chosen block the
classes have a common positive scalar modulus. At the other blocks the
moduli are strictly greater. For irreducible inducing factors, weak-support
uniqueness transfers these conditions to the fine classes of a cuspidal flow.

`IsKPWeakCuspidalFlow.norm_scalarPowerValue_lt_of_ne_one` compares the scalar
power values on a chosen factor of a two-block tensor and a factor in the same
position of a tensor receiving its weak cuspidal flow. The factors being compared
are irreducible. The weak classes in the flow have one positive rank, the
classes from the chosen block have a common positive modulus, and the classes
from the other block have larger modulus. The product formula uses the
hypothesis that the block comparison maps can be chosen with cochain identically
one.

The rank sum of each weak support counts its members times their common rank.
Thus the chosen block receives as many classes as it sends. If it receives no
class from the other block, its incoming and outgoing fibers coincide. Since
there are two blocks, the permutation preserves every coarse coordinate label,
so `Geometric.eq_of_block_labels` identifies the minimal representative with
the identity. For a nonidentity representative, a class of larger modulus
therefore enters the chosen block, and the weak-support scalar product strictly
increases.

`IsKPWeakCuspidalFlow.norm_scalarPowerValue_lt_of_separated_support` applies
this comparison under `HasKPSeparatedWeakSupport` when the shape has two
blocks.

This is the modulus comparison for the covered geometric lemma, obtained from
`IsKPWeakCuspidalFlow`, `IsKPWeakCuspidalSupport.sum_fst_eq`, and
`IsKPWeakCuspidalSupport.scalarPowerValue_eq_prod`. It formalizes the
least-modulus comparison at a common segment endpoint in the reduction used in
Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean local field*,
proof of Theorem 7.5, via Lapid and Mínguez, *On parabolic induction on inner
forms of the general linear group over a non-archimedean local field*,
Appendix A.7 and the reduction to Mínguez and Sécherre, §7.3.3.
