# Lifting a discrete-series parameter to the inverse Cayley wall

Fix a real Cartan root triple and a theta-stable Cartan whose inverse Cayley
Cartan is compact. The parabolic pair has split part equal to the split part
of the initial Cartan. Let $B$ be its norm-one Levi Cartan and $k$ the
compact inverse Cartan.

`wallParameterLift` is the linear extension determined by two existing
coordinate maps. Write $E$ for `wallLeviCartanEquiv` and write the compact
wall chart as $(z,r)\mapsto Tz+rN$. The lift of a form $p$ on $B$ is

$$\lambda(Tz+rN)=p(E^{-1}z).$$

The chart identity gives both vanishing on $N$ and recovery of $p$ by
`wallLeviForm`. Conversely `wallLeviForm_injOn` gives recovery of any form
on $k$ vanishing on $N$. Since $N$ is the normalized coroot generator of
the inverse Cayley root, coroot evaluation on the lift vanishes. Positivity
of the root's self-pairing implies that its pairing with the lift is zero.

`exists_wallParameterLift` applies this construction to the parameter of a
connected constituent of a given irreducible discrete series. It uses
`exists_connectedDiscreteSeriesParameter` for a prescribed Haar measure.
Regularity on the Levi and `isRegularParameter_wallLeviForm_iff` show that
no root vanishing on $N$ is singular for the lift. This leaves open the
possibility of other singular roots with nonzero value on $N$. The
construction alone gives no integrality assertion on $k$.
