# Rational Levi chambers and imaginary shifts

For a source Levi \(M\) in \(X\), `rationalChambers` first constructs
chambers on the fixed apartment and identifies the prescribed height
lattice there. The translation formula then holds for every realization
of the chamber data.

## A common fixed apartment

Choose a maximal split torus \(T\) in \(M\). By `apartmentAlignment` a
rational inner correction of the twist on \(M\) induces an action
\(\sigma\) on \(T\) fixing a regular cocharacter. By `leviApartmentExtension`,
\(T\) is maximal split in \(X\) as well, and a based action for the
ambient twist induces the same \(\sigma\).

The finite geometric outer order of the ambient twist allows
`rationalApartmentMetric` to choose invariant Euclidean coordinates.
In these coordinates `rationalFixedApartment` realizes the fixed space
by an isometric inclusion \(f\) and gives the finite set \(R\) of roots
on that space. Equality of the two torus actions lets us use this
apartment with the original action on the Levi. Its Levi flat \(a\)
is the inverse image by \(f\) of the central directions of \(M\).
The theorem `apartmentChamberGeometry` supplies `ChamberGeometry`
on this precise triple \((R,a,f)\).

## Chambers and relative heights

`ChamberGeometry.nonempty_system` chooses a common maximal compact open
subgroup by `semistandardCompact`. Its factorizations give Levi components
in all chambers. For two adjacent chambers, the compact subgroup induced on
their wall Levi gives the positivity of the height difference along the
wall normal. The resulting `ChamberSystem` retains the covering by parabolics,
the base radical, the central fixed points realizing the chambers and the
contraction test for their radicals.

`ChamberSystem.toRationalChambers` normalizes the parabolic charts with
the source measures and takes the relative heights of the Levi components.
It also equips the flat with full coordinates. Indeed, evaluating the fixed
characters identifies the frame's height lattice with the twisted height
image. Composing with the given isomorphism \(e\) and transporting a lattice
basis gives the real linear equivalence \(p:E\to a\) in `ChamberFrame.realize`.
On actual twisted heights this is the frame height. Its difference from
the relative projection lies in the common root kernel. On a lattice point
\(x\), membership of \(p(x)\) in the relative space is equivalent to the
vanishing of the ambient Levi height of \(e^{-1}(x)\). This keeps the
prescribed lattice coordinates throughout the construction.

## Translation on the torus

For **any** rational chamber realization \(p\), the shift sends a real
continuous linear functional \(\ell\) to the class of \(\ell\circ p\)
modulo periods. The topology on the space of linear forms on \(E\) is
induced by pointwise evaluation. At a fixed \(x\in E\) the map
\(\ell\mapsto\ell(p(x))\) is continuous by continuous evaluation on the
strong dual of \(a\). Composing with the quotient map proves continuity
of the shift without putting a norm on \(E\).

For \(x\in\Lambda\), `phase_add` splits the phase at the translated point
into the original phase and the phase of the shift. Evaluating the chosen
representative by `phase_mk` gives the factor
\(\exp(\ell(p(x))\,i)\). This proves the claimed sign and normalization
for every torus point and every chamber realization.
