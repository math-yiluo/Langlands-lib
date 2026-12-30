# Local boundedness of normalized orbital integrals on one Cartan

`orbitalLocalBound` proves [OrbitalLocalBoundStatement](OrbitalLocalBound.md)
by applying [the reduction to a volume estimate](CartanSaturationReductionProof.md)
to [the compact saturation bound](CartanSaturationProof.md). The reduction
uses the case in which the field and Lie algebra lie in the same universe.

Fix a regular $x$ and a Schwartz–Bruhat test $f$. The compact set for
the saturation estimate is the nonzero locus of $f$. For a regular $y$
with the same rational stabilizer as $x$, write $\delta$ for its
half-discriminant and $S_y$ for the part of the stabilizer quotient on
which the orbit map at $y$ lands in this compact set. The Weyl measure
formula on a parameter neighbourhood of $y$ times $S_y$ contributes a
factor $\delta^2$. The saturation estimate bounds the ambient volume
by a constant times $\delta$ times the parameter volume. Cancelling
gives a uniform bound for $\delta\,\nu(S_y)$, where $\nu$ is the
quotient measure at $x$.

The reduction identifies this measure with the prescribed quotient
measure at $y$ by `Kernel.measures_congr_ν`. Multiplying the bound by
a bound for $\lvert f\rvert$ controls $\lVert P.J\,y\,f\rVert$. The
constant is independent of $y$, so the whole ambient space serves as
a neighbourhood of each point of the Cartan, including singular points
and zero.
