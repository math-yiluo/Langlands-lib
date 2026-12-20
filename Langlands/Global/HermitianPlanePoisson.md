# Poisson summation for an extended Hermitian space

Fix a finite dimensional rational algebra $D$, a finite set $I$ and a
rational basis $e$ of $V=D^I\times D\times D$. The last two coordinates
form the hyperbolic plane. `planeHaar e` transports the additive measure
`rectangleMeasure ℚ 1 d` to the real and finite factors of the adelic space
by the inverse of `planeRow e`, where $d$ is the size of the basis.
`planeDomain e` is the preimage of the row domain. By `planeRow_lattice`,
the row map intertwines translations by the vector lattice and by rational
rows. Hence this is an additive fundamental domain of mass one.

`planeRowTest e f` expresses a function in those row coordinates. The
change of variables preserves integrability and transports the absolute
summability of the periodization of a row-dominated function to each
translate of the vector lattice.

For a simple $D$ with involution and a diagonal block with symmetric unit
entries, `hasSum_planePoisson` gives

$$
\sum_{\gamma\in V(\mathbb Q)}\widehat f(\gamma)
=\sum_{\gamma\in V(\mathbb Q)} f(\gamma)
$$

when `planeRowTest e f` belongs to `schwartzBruhat ℚ d`. Here the transform
integrates against `adelicPlanePairing` with `planeHaar e`. The argument
extends the change of coordinates in `HermitianFramePoisson`.
`planeRowTest_fourier` uses `planeRow_pairing` under the integral. The
frequency index uses `planeDualCoordinates` while the original sum uses
`planeRowIndex`. Both index maps are bijective, so reindexing the two sides
of `hasSum_poisson` gives the asserted identity with convergence of the
transformed sum.
