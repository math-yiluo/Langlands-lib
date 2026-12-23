# Almost compact orbital classes on the twisted source

Mœglin–Waldspurger, vol. 1, II.1.6, printed pp. 197–198, extends
orbital integrals by a height cutoff at the height of the conjugacy class
and forms the quotient $I_{\mathrm{ac}}$ by the joint kernel of all
regular orbital integrals.

`sourceChart A` uses `SimultaneousTransfer.SourceSpace` and the realized
rational height of `TwistedHeight`. Its compact test space is definitionally
`A.tests`. Thus the regular forms are `A.D.normalized A.d`, with the
square root discriminant and character $\omega(g)$ on the quotient by
the rational points of the connected centralizer. The Haar coordinates
are those fixed by the source. For every height set `heightOrbitCut` is
clopen by local constancy, and saturated since in each fixed character
coordinate the two terms from $g^{-1}$ and $\theta(g)$ cancel. The
indicator projection at the orbit height then gives
$I(p,(b\circ H)f)=b(H(p)) I(p,f)$ for compact $f$.

Consequently `(sourceChart A).almost` uses the normalized orbital form on
$1_{\{H(p)\}}(H)f$ at each regular point $p$. Its quotient is the
almost compact orbital quotient of II.1.6 in this chart. The subspace
`almostOn A S` tests support on $S$ by requiring vanishing on raw tests
zero throughout $S$. `almostGeom` uses the same finite rational orbit
condition as `GeometricTransfer.sourceGeom`, now on almost compact
classes. `restrictGeom` is the transpose of the inclusion of compact
classes restricted to these spaces. These definitions concern ordinary
geometric distributions, including the full Levi case of the recursion.
