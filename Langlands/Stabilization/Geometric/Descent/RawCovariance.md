# Change of measure and representative in central projection

`RawInvariant.agreesOver_iff_covariantAt` characterizes agreement of
realized row masses in a simultaneous rational class by two laws for
the raw coefficient. The calculation concerns the invariant input to
the rational sums in James Arthur, *A stable trace formula II. Global
descent formulas*, (1.4) and (2.8). It uses the ratio convention of
*A stable trace formula I. General expansions*, (1.4), and the summand
of (2.6) with the raw coefficient of (2.4).

For a rational representative \(x\) let \(f(x,m)\) denote its raw
coefficient for an orbital quotient measure \(m\). The following two
conditions define `CovariantAt`.

* `ScalesAt` requires \(f(x,m)t=f(x,n)\) for the positive scale \(t\)
  with \(m=t n\).
* For each representative \(y\) in the same simultaneous rational
  class meeting the levels there must exist measures \(m,n\) and a
  central element \(z\) over the specified places such that
  `OrbitalLift.MovedBy` transports \(m\) to \(n\) by conjugation and
  translation by \(z\), and
  \(f(y,n)=\chi_S(z) f(x,m)\).

The equivalence requires these laws only at representatives \(x\)
meeting the levels, with the given semisimple image, nonzero weight
and at least one orbital ratio. It makes no assertion about arbitrary
raw functions satisfying the laws automatically.

For the proof, the central-unit stabilizer sets agree within the
class, and their common order is nonzero. Cancelling its reciprocal in
the row masses leaves the raw coefficient times the orbital ratio.
Nonvanishing of the orbital basis vector and linearity in the measure
show that the ratio for \(m\) is \(t\) times that for \(n\). Equality
of products therefore gives `ScalesAt`. In a change of representative
the transported measure has ratio multiplied by \(\chi_S(z)^{-1}\)
by `DistributionBasis.OrbitalRatio.moved`. Equality of products forces
the asserted character law for every such transport. A transport exists
by membership in the same orbit.

Conversely the two factors of the character cancel for a single pair
of transported measures. Inverse scaling at both representatives then
gives equality of products for the two original measures. The two
representatives have equal weights and orbital labels, so the same
restrictions apply to both.
