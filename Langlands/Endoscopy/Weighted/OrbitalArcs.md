# Orbital charts and comparison along matched sequences

`OrbitalShifts.ChartFamily` collects the ordinary chart calculation
`ChartDescent` and the calculation `ClassLift.Descent` at each auxiliary
node. Each calculation may use its own finite set of characters. The
ordinary set lies in the source arrangement $S$, and every auxiliary
set lies in the target arrangement $S'$. This is a derived form of the
deformation argument of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.4.4–8, pp. 303–309, under the bound in
I.6.1 (Hyp), p. 157, used in II.4.1, p. 300.

## From the charts to the induced shifts

Given a pair of matched sequences for $S,S'$, each sequence separates
constants from positive logarithmic products by `ShiftArc.separates`.
In `ChartFamily.induced` the rational translation on the source comes
from the ordinary labels. Its test map is the prescribed pullback, so
`ChartDescent.apply` supplies unit descent for this translation.
`unitDescent_common` realizes the ordinary calculation on the larger
set $S$ by restricting the region of the estimate.

The stable point translation acts on the stable labels. For every
auxiliary node `ClassLift.motion` uses this same action and its unit
factors, and `UnitMotion.common` enlarges the exceptional set to $S'$.
`auxiliaryRows` gives the shift expansion for the lifted distribution.
The chart calculations also give the unit norms needed in `classGerms`
to apply the equisingular slice hypotheses. This constructs the input
to `InducedShifts.common_on_pair` with the original matched sequences.

## Consequences and hypotheses

`ChartFamily.eq_on_pair` identifies equality of the two forms on the
stable geometric subspace with pointwise equality of the regular sums.
The implication from the sums evaluates a common polynomial at zero for
each distribution. The converse uses the regular evaluations.
`ChartFamily.eq_iff_regular` constructs the pair using the cardinal
and dimension bounds, requiring symmetry of $S$ when $p\leq 5$.

`ChartFamily.compare` also gives finite orbital support of the transfer
and the equality

$$r^{\mathcal E}(\delta)=r({}^t T\delta)$$

for each stable distribution of finite orbital support. Both sides
use the original transfer, unit forms, induced coefficients and Haar
coordinates. `InducedClasses.chartFamily_iff` applies the equivalence
to every member of a family, allowing the two tori to vary with the
member.

The field is nonarchimedean local of characteristic zero. The field and
both test spaces `P.A.Test` and `P.B.Test` lie in `Type t`. The orbital
indices `P.A.Index` and `P.B.Index` lie in `Type v`, with `v` independent
of `t`. The results assume the matching,
class, topological, orbital, measure and slice data of `InducedRegular`,
`InducedClasses` and `OrbitalShifts` as well as the chart calculations.
They give no construction of those data for arbitrary unramified groups.
