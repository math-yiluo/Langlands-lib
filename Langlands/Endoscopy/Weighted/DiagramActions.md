# Galois action on the two summands

`DiagramActionsStatement` isolates the equivariance assertion at the
start of §5.3, p. 151, of Waldspurger, *À propos du lemme fondamental
pondéré tordu*. The transport identities and the removal of the Weyl
corrections come from *L'endoscopie tordue n'est pas si tordue,
intégrales orbitales*, manuscript §3.5 (2)–(3), p. 31, and §3.6
lemma (ii), pp. 33–34.

Use the tori of `DiagramAmbient`. The five actions \(a,b,d,h,g\) are
on the data of the simply connected groups \(M'_{\epsilon,\rm SC}\),
\(\bar H_{\rm SC}\), then \(M'_\epsilon,\bar H,\bar G\), respectively.
Only the first two actions are required to preserve the specified
simple systems. The convention for a left action on cocharacters is
the inverse of the contravariant `coweightEquiv`.

For each group element, `DiagramTransport` asks for a lift on the
original torus and records how it acts on the quotient and fixed tori
and on the torus of \(\bar H\). In §3.5 the lift is
\(\bar m(\sigma)\sigma\). The correction on the quotient results
from the choice of Borel pair of \(M'_\epsilon\), that on the fixed
torus from the choice for \(\bar G\), and that on the endoscopic
torus from the choice for \(\bar H\). The last two equations record
the action induced on each simply connected cover. All these
comparisons allow Weyl factors. The lift and the factors may be
chosen separately for each element.

The conclusion identifies the based root permutations, shows that
the multipliers are invariant and asserts equivariance of any
`IsDiagramSplitting` over a characteristic-zero field. It uses the
actions without the Weyl factors. On the semisimple part the point
is that corresponding reflections agree under the comparison, so
the discrepancy between the two based actions is a Weyl element
preserving a base. On each centre Weyl elements already act trivially.
`diagramCenterAction` restricts the lattice action using the common
kernel of the roots. The assertion over a field uses linear scalar
extension, with the group acting trivially on coefficients. It
concerns the comparison of lattices and does not construct the
geometric lifts.
