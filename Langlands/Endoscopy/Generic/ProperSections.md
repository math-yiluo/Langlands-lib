# Proper endoscopic induction from local sections

`ProperSectionsStatement` is a conditional nonarchimedean reduction of
AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, Theorem D.1.2 (p. 180), using the argument of Appendix D.3
(pp. 182–187). For a smooth packet of size greater than one and an
algebraic parameter action, assume `ECR2`, `LowerStrong` and `Sections`
for every realization in `ProperPackets` at every proper element of the
centralizer. Then the given Whittaker datum has exactly one generic member
and its pairing is identically one (`SmoothConjecture`).

The extra local hypotheses in `EndoscopicPacket.Sections` describe a way
to perform the comparison in D.3. The two germ models carry orbit fibers
with quotient measures. Whittaker lattices are required at the distinguished
source orbit and at every regular orbit on the endoscopic side. The same
additive character is used on both sides. The source weight at a regular
orbit \(a\) is
\[
   (\Delta_w/\Delta_{\mathrm{opp}})\,\mathrm{pair}(a),
   \qquad \mathrm{pair}(a_0)=1.
\]
All endoscopic weights are one. The two Kottwitz identities for the Weil
data are hypotheses. The coset volume and Fourier integral conditions use
the given rows of orbits, with \((\Delta_w/\Delta_{\mathrm{opp}})^{-1}\)
in the integral condition. The hypotheses also specify the dimension
equalities with common rank, orbital matching on chart neighborhoods,
contraction of the scalar and radius, and simultaneous square shifts for
the two Lie brackets.

`GermModel.SectionLaw` describes the base row on either side. Its terms
represent distinct rational orbits in a single fiber of \(f\), and equality
of \(f\)-values persists under dilation by \(c^2\). For each regular
nilpotent representative with its prescribed integral, a section continuous
at \(f(0)\) passes through the representative and gives a local
parametrization up to a compact open subgroup \(K\). Some row term of
weight \(\Delta(a)u\) has conjugates whose dilates lie on this section for
all sufficiently large \(n\). If the nilpotent intersection mass is
\(b\ne 0\), the corresponding intersection mass for that term must be
\(u(\mathrm{dilationRadius}(c)^{\dim})^n b\), where \(\dim\) is the
dimension in the germ data. These section, mass, lattice and transfer
conditions remain explicit inputs to the reduction.
