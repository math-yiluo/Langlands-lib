# A common Hecke level for spectral moments

`KPArchRadial.finiteAction` integrates the finite-place representation $\sigma$
against a Hecke test function, with the same Haar measure $\nu$ used to define
Hecke convolution. This gives a concrete level operator for the spectral
reduction in `KPArchSpectralMoments`.

`finiteAction_mul` applies the integrated convolution identity. For a compact
open subgroup $K$, let $P$ be the action of $1_K/\nu(K)$. The Hecke algebra
identities for `normalizedIndicator` give $P^2=P$ and $Y(f)P=Y(f)$ whenever
$f$ is right $K$-invariant. The indicator is real and invariant under inversion,
so inversion invariance of the measure makes $P$ symmetric. Commutation with
an operator and preservation of a closed summand both pass from the group
action to its integral, the latter by applying the orthogonal projection
inside the integral.

`IsScaledPowerFamily.finiteLevelMoments` uses these facts for a family $f_x$
at a common right level. Write $U_j$ for the integrated archimedean powers.
Assume that the two actions commute, $P U_1$ is trace class, and there is a
Hilbert sum of invariant summands. If the trace of the compression of
$Y(f_x)U_{2k+1}$ on each summand $i$ factors as $L_i(x)C_i(k)$, then the
full traces satisfy `HasSpectralMoments` for $L$. This follows by substituting
$P$ and $Y(f_x)$ into `IsScaledPowerFamily.spectralMoments`.
