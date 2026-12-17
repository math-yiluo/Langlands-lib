# Separating the orbital Fourier transforms

`orbitalSeparation` proves `OrbitalSeparationStatement`. For a finite family
of distinct orbits, the Fourier transforms of the orbital integrals are
linearly independent on the full Schwartz–Bruhat space. Each stabilizer
quotient carries a nonzero measure whose image in the ambient space is
finite on compact sets.

This is the separation step in Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, Appendix D.4, pp. 188–189, with the analogous comparison in D.3,
p. 185 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
Once transfer gives an equality on all tests, subtracting the two sides
gives a linear relation to which the theorem applies. The construction
and local finiteness of the particular nilpotent measures are separate
inputs to this application.

## Inverting the test transform

Write \(T\) for `pairingFourierSB`. The symmetric nondegenerate pairing and
the nontrivial additive character give a self-dual bicharacter by
`isSelfDualBicharacter_pairingCharacter`. For the chosen Haar measure,
`exists_pos_bicharacterFourier_bicharacterFourier` supplies one real
\(C>0\) with \(T^2\varphi(y)=C\varphi(-y)\) for every Schwartz–Bruhat test.
Consequently \(T^4\varphi=C^2\varphi\), and \(C^{-2}T^3\varphi\) maps to
\(\varphi\). Thus a linear relation among \(D_i\circ T\) gives the same
relation among the \(D_i\) on every test.

## Passing to compact sets

Let \(m_i\) be the image of \(\nu_i\) under the orbit map
\(p_i:G_{x_i}\backslash G\to Y\). This map is continuous because its
composite with the quotient projection is \(g\mapsto g^{-1}x_i\).
The characteristic function of a compact open set
\(U\) is a Schwartz–Bruhat test. Its pullback is the characteristic function
of \(p_i^{-1}(U)\). Integrating gives
\[
  0=\sum_i c_i D_i(\mathbf 1_U)=\sum_i c_i m_i(U).
\]

For a compact \(K\), order its compact open neighborhoods by inclusion and
take the filter `atBot`. Intersections keep this family directed downwards.
Every open set containing \(K\) contains one such neighborhood, by a finite
cover by translates of compact open subgroups. Each \(m_i\) is a Borel
measure finite on compact sets in the second-countable locally compact
Hausdorff space \(Y\). Outer regularity therefore gives
\(m_i(K)=\inf_{U\supseteq K} m_i(U)\) over this family. Monotonicity gives
convergence to the infimum. The limit is finite by hypothesis, so taking real
values, embedding into \(\mathbb C\), multiplying by \(c_i\) and summing
over the finite family preserve the limits. Hence \(\sum_i c_i m_i(K)=0\).

## A compact subset of one orbit

The orbit of \(x_i\) is a countable union of compact sets since \(G\) is
sigma-compact and its orbit map is continuous. The preimages of these
compact sets cover the whole stabilizer quotient. Since \(\nu_i\ne0\), one
of the sets \(K\) satisfies \(0<m_i(K)<\infty\). All the other orbit maps have empty
preimage of \(K\), so the last relation reduces to \(c_i m_i(K)=0\). This
gives \(c_i=0\) for each \(i\), without imposing any condition on the
intersections of the orbit closures.
