# The Hilbert-space isometry for parabolic refinement

For the refinement of \(P\) by a parabolic pair \(Q\) of its zero Levi,
`ParabolicPair.refinementSmoothMap` takes a smooth direct section \(f\)
to the outer compact-picture vector associated with
\(k\mapsto [k_0\mapsto f(kk_0)]\). Linearity follows from the linear
maps to \(L^2\) on the inner and outer compact groups.

The compact-picture norm identity and density of the embedded smooth
sections give `ParabolicPair.refinementIsometry` from the direct
induction Hilbert space to the iterated induction Hilbert space.
For a smooth section, the outer compact extension recovers the
curried section on the whole group by inducing covariance. Thus
currying commutes with left translation on smooth sections, and
continuity extends this identity to the Hilbert space.

The map implements the norm-preserving direction of the induction
in stages construction in Knapp, *Representation Theory of Semisimple
Groups* (1986), Chapter VII, §2, equation (7.5).
