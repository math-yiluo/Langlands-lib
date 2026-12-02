# Finite morphisms over a strict henselization

For a finite morphism `Z ⟶ X`, the pullback to the strict henselization at `x` is a coproduct indexed by the points over its closed point. For each of these points, `strictHenselizationClosedFiberPoint` chooses a geometric lift with values in the field of `x`. The corresponding coprojection has source the strict henselization of `Z` at that lift.

The finite geometric fibre supplies the lifts and proves finiteness of the index. The affine strict-localization result gives open and closed immersions, which transport to the small strict henselizations. Since the finite projection is closed, every point specializes to one over the closed point of the base. The component containing that specialization is open, so it contains the original point. If two components meet, closedness puts each component's closed point in the other component. The two closed points then specialize to each other, and the scheme's separation axiom for points identifies them. The disjoint open cover gives the coproduct, and its pullbacks remain disjoint open covers.

This implements the strict-local decomposition used to compute finite direct images. [Stacks Project, proof of Proposition 59.55.2](https://stacks.math.columbia.edu/tag/03QP) and [Lemma 59.32.5](https://stacks.math.columbia.edu/tag/03QJ).
