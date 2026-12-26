# Lie lattice masses and grade-kernel masses

This module states two inputs for `GradeKernelVolumeStatement` of the module
`FacetHeightLawInputs`. That statement asserts, for a realized normalized chart
`C` with a base model `G₀ : C.Base v₀` and coordinates `f`, that
\(\mathrm{mes}(A_z)\sqrt{|\text{grade}_{z,0}|}\) does not depend on the
position \(z\). Here \(\mathrm{mes}(A_z)\) is `G₀.gradeKernelVolume f hr hz`,
the mass of the grade kernel \(A_z\) for the Haar measure on the rational points
that gives the integral points of the base model mass one, and
\(\text{grade}_{z,0}\) is `t.grade z 0`. The two inputs separate a statement
about the Lie algebra alone from a comparison of the group with the Lie
algebra. The module `FacetGradeKernelVolumeReduction` proves that together
they imply `GradeKernelVolumeStatement` (`gradeKernelVolume_of_inputs`). This
module states the two inputs and does not prove them.

## Setting

The rational Lie algebra `RationalLie.Space C.G` carries its module topology
over \(F\) (`lieSpaceTop`, `moduleTopology F _`) and the Borel σ-algebra
(`lieSpaceMeasurable`). A Haar measure on it is a measure `m` with
`m.IsAddHaarMeasure`, and `m.real s` is the mass of `s` as a real number.

For a position \(z\) write \(L_z\) for the depth-zero lattice `f.lattice z 0`
(all toral coordinates of valuation at least \(0\), every root coordinate
\(a\) of valuation at least the root depth `rootDepth z 0 a`) and \(S_z\) for
the strict depth-zero lattice `f.strict z 0` (the same bounds, strict). Both
are compact open subgroups (`LatticeTopologyStatement`, proved as
`latticeTopology`), and the leading-term reduction identifies \(L_z/S_z\)
with the finite grade `t.grade z 0` at a position of a realized chart
(`Chart.Realizes.gradeEquiv`). When the chart lattices are identified with
Moy–Prasad lattices (step (S1) in the Markdown of `FacetHeightLawInputs`),
\(L_z\) and \(S_z\) are \(\mathfrak g_{z,0}\) and \(\mathfrak g_{z,0+}\).

## Statements

Both statements quantify over a based datum `D` with index sets `W`, `R`, a
finite field `k`, a nonarchimedean local field `F` with field frame `A`,
tame frame `B` and tame grading `P`, a chart `C : Chart R P`, words
`w : Words W`, a transport `t : Transport R k`, positions and `N : ℕ`. They
assume `WaldspurgerGood N (ringChar k)`, `Module.finrank ℤ D.X ≤ N`,
`C.NormalizedBy w` and a realization `C.Realizes t`, as
`GradeKernelVolumeStatement` does.

- `LatticeMassProductStatement`: for positions \(z, z'\) with
  `t.Position z` and `t.Position z'`, coordinates `f : C.Coordinates` and
  every Haar measure `m` on the rational Lie algebra,
  \[ m(L_z)\,m(S_z) = m(L_{z'})\,m(S_{z'}). \]
- `GradeKernelLieMassStatement`: with moreover `t.Position v₀`, a base model
  `G₀ : C.Base v₀`, coordinates `f` and positions \(z, z'\) with
  `t.Position z` and `t.Position z'`, there is a Haar measure `ν` on the
  rational Lie algebra with
  \[ \mathrm{mes}(A_z)\,\nu(S_{z'}) = \mathrm{mes}(A_{z'})\,\nu(S_z). \]
  Both sides are homogeneous of degree one in `ν`, and any two Haar measures
  differ by a positive constant factor, so the identity for one Haar measure
  gives it for all of them. Since \(\nu(S_z)\) and \(\nu(S_{z'})\) are
  positive and finite (compact open subgroups), the identity says that
  \(\mathrm{mes}(A_z)/\nu(S_z)\) does not depend on the position.

## Mathematical origin

Both statements are additional to the sources. They isolate the two
ingredients of the Haar measure normalization that Waldspurger uses.

- Waldspurger (2006), Lemme 3.1.1, fixes the Haar measure on \(G_d\) for
  which \(G_{d,v}\) has mass \(|\bar G_{d,v}|\,q^{-\dim \bar G_{d,v}/2}\) at
  every \(v\in V^d_{(p)}\). Its proof reduces this to the masses
  \(q^{-\dim\bar G_{d,v}/2}\) of the kernels \(K_{d,v}\) of the reductions,
  that is of the pro-unipotent radicals. Waldspurger (2009), §4.1 (p. 1776),
  uses this normalization.
- On the Lie algebra, the corresponding normalization comes from duality.
  Moy and Prasad (1994), §3.5, define the filtration of the dual
  \(\mathfrak g^*\) and its duality with the filtration of \(\mathfrak g\).
  For a nondegenerate invariant pairing and an additive character normalized
  so that the annihilator of \(\mathfrak g_{z,0+}\) is \(\mathfrak g_{z,0}\)
  (see the discussion of `GradeKernelVolumeStatement` in the Markdown of
  `FacetHeightLawInputs`), the self-dual Haar measure gives a lattice and its
  dual masses with product one. Then \(m(L_z)\,m(S_z)\) is the same at all
  positions for the self-dual measure, hence for every Haar measure. This is
  `LatticeMassProductStatement`. The duality pairs the coordinates of
  opposite roots, which is where the normalization of the chart enters.
- Waldspurger (2009), p. 1790, recalls the natural correspondence between Haar
  measures on a reductive group over \(F\) and on its Lie algebra, through
  invariant differential forms of top degree. He applies it to the unipotent
  radical \(U'_d\) of a parabolic subgroup, with the smooth group scheme
  structure induced from \(L_{d,v'}\), and obtains
  \(\mathrm{mes}(U'_d\cap L_{d,v'})=\mathrm{mes}(\mathfrak u'_d\cap\mathfrak l_{d,v',0})\).
  The source phrases the equality of the masses of the integral points for
  nilpotent groups, and uses it for a unipotent group. It fails for tori: on
  the split \(\mathbb G_m\), with the corresponding forms \(dx/x\) and \(dx\)
  normalized so that \(\mathcal O\) has mass one, the units have mass
  \(1-q^{-1}\).
- `GradeKernelLieMassStatement` asks for a different comparison, which
  neither source states: \(\mathrm{mes}(A_z)\) is proportional to
  \(\nu(\mathfrak g_{z,0+})\) with a factor independent of \(z\). Moy and
  Prasad (1994), §3.2 (p. 399) and §3.8 (pp. 400–401), identify the
  successive quotients \(G_{z,r}/G_{z,r+}\) with
  \(\mathfrak g_{z,r}/\mathfrak g_{z,r+}\) for \(r>0\). These are
  isomorphisms of quotients only. The group \(G_{z,0+}\) itself is not
  isomorphic to the abelian group \(\mathfrak g_{z,0+}\): for split
  \(\mathrm{SL}_2\) at a hyperspecial vertex, \(I+\pi E_{12}\) and
  \(I+\pi E_{21}\) lie in \(G_{z,0+}\) and do not commute. The quotient
  isomorphisms give equal indices
  \([G_{z,0+}:G_{z,s}]=[\mathfrak g_{z,0+}:\mathfrak g_{z,s}]\) for \(s>0\),
  hence
  \(\mathrm{mes}(G_{z,0+})/\nu(\mathfrak g_{z,0+})=\mathrm{mes}(G_{z,s})/\nu(\mathfrak g_{z,s})\).
  That this ratio, at a sufficiently deep level \(s\), does not depend on
  \(z\) is a further step with its own justification, for instance a
  comparison of the masses of \(G_{z,s}\) and \(\mathfrak g_{z,s}\) for large
  \(s\) with a constant valid at all positions. Finally
  \(A_z=Z_b\,G_{z,0+}\), and the index
  \([A_z:G_{z,0+}]=[Z_b:Z_b\cap G_{z,0+}]\) does not depend on \(z\) (steps
  (S2) and (S3) in the Markdown of `FacetHeightLawInputs`). So
  \(\mathrm{mes}(A_z)=[A_z:G_{z,0+}]\,\mathrm{mes}(G_{z,0+})\) with a constant
  index, which gives `GradeKernelLieMassStatement`. The route also needs the
  identification of the chart lattices with the Moy–Prasad lattices (step
  (S1)).

## How the two statements give `GradeKernelVolumeStatement`

Write \(n_z=|\text{grade}_{z,0}|\). Since \(L_z/S_z\) has \(n_z\) elements,
\(m(L_z)=n_z\,m(S_z)\), so `LatticeMassProductStatement` says that
\(n_z\,m(S_z)^2\) does not depend on \(z\). Taking positive square roots,
\(\sqrt{n_z}\,m(S_z)\) does not depend on \(z\). Combined with the constancy of
\(\mathrm{mes}(A_z)/m(S_z)\) from `GradeKernelLieMassStatement`, the product
\(\mathrm{mes}(A_z)\sqrt{n_z}\) does not depend on \(z\). The Lean proof is in
the module `FacetGradeKernelVolumeReduction`.

## Sources

- J.-L. Waldspurger, *Endoscopie et changement de caractéristique*, J. Inst.
  Math. Jussieu 5 (2006), no. 3, 423–525, read in the author's manuscript:
  §3.1, Lemme 3.1.1 and its proof (p. 29 of the manuscript; the Haar measure
  on \(G_d\) and the masses of \(K_{d,v}\)).
- J.-L. Waldspurger, *Endoscopie et changement de caractéristique :
  intégrales orbitales pondérées*, Ann. Inst. Fourier 59 (2009), no. 5,
  1753–1818: §4.1 (p. 1776, the masses of \(G_{d,v}\) and \(G_{d,v,+}\));
  p. 1790 (the correspondence of Haar measures on a reductive group and its
  Lie algebra, applied to the unipotent radical \(U'_d\) with the smooth model
  induced from \(L_{d,v'}\) to give
  \(\mathrm{mes}(U'_d\cap L_{d,v'})=\mathrm{mes}(\mathfrak u'_d\cap\mathfrak l_{d,v',0})\)).
- A. Moy and G. Prasad, *Unrefined minimal K-types for p-adic groups*,
  Invent. Math. 116 (1994), 393–408: §3.2 (p. 399) and §3.8 (pp. 400–401),
  the isomorphisms of the successive positive-depth quotients of the group
  and Lie algebra filtrations; §3.5 (pp. 399–401), the filtration of the
  dual of the Lie algebra.
