# Local sections and adelic Hecke integrals

Fix a finite place $v$, inducing data with two blocks and a function $\psi$ on adelic points. `HasBlockSwapLocalSections` requires that in some right half-plane and at every adelic point $g_0$ with trivial $v$-component the function
$$
h\longmapsto \psi_z(g_0\,\iota_v(h))
$$
satisfies `IsTwoBlockLineSection`. Here $\iota_v$ inserts a matrix at $v$ and $\psi_z$ is the twist along the centred line. In particular the assumption concerns the normalized restriction to the local parabolic and the separate Levi eigenfunctions.

`HasBlockSwapLocalSections.localHeckeScalar` derives the local Hecke equations for every adelic point. Write $g=g_0\iota_v(x)$ using the matrix of the $v$-component of $g$. By `IsTwoBlockLineSection.eigenfunction` the local section at $g_0$ satisfies the eigenfunction equation at $x$. Multiplicativity of insertion identifies the integrand with the one at $g$. The same identity gives right spherical invariance there.

`HasBlockSwapLocalSections.heckePair` then applies `hasBlockSwapHeckePair_of_localHeckeScalar`. It additionally assumes split equivariance of $\psi$ and a spherical vector for the canonical local action with prescribed standard Hecke eigenvalues. The output supplies common finite sums for the section and the pullback of that vector. The local section condition and the existence of a nonzero packet pairing are separate issues.
