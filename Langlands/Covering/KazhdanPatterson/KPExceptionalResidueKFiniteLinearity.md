# Linearity of the exceptional residue on compact-finite sections

`IsKPExceptionalResidue.map_add_smul_kFinite` gives additivity and complex homogeneity
on `kpArchimedeanFiniteEisensteinSections`. It adapts the argument of
`KPExceptionalResidueLinearity` to continuations specified only on this submodule.
The ambient functions `Eis` and `θ` need satisfy no identities off the submodule.

Suppose the character and its exponent satisfy `IsKPEisensteinCharacter` and
`IsKPEisensteinExponent`. In the dominant chamber use the flat family of each input.
For additivity the absolute convergence lemma for the full section space applies to
the two inputs by projection from the intersection defining compact-finiteness.
Homogeneity uses the scalar identity for the series. Sums and scalar multiples stay
in the compact-finite submodule, so the assumed chamber identity applies to them too.
For fixed group argument the meromorphic identity theorem now gives both equalities
on the common domain of holomorphy \(U\).

`IsKPExceptionalResidue.map_add_kFinite` and `IsKPExceptionalResidue.map_smul_kFinite`
pass the equalities to the normalized limits at zero under an explicit nontriviality
assumption on the filter. In the combined theorem, density of \(U\) follows from the
meromorphy hypothesis at the zero section and identity group element. With meromorphy
of each \(\Lambda_{ij}\) on the plane for \(i<j\), this gives nontriviality by
`neBot_nhdsWithin_kpExceptionalResidueDomain`. Hence uniqueness of limits applies.
