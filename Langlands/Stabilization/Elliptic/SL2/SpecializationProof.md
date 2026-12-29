# Regular stabilization of SL₂ for split endoscopic extensions

`Langlands.Stabilization.Elliptic.SL2.specialization` proves
[`SpecializationStatement`](Specialization.md) assuming
`GlobalTorusTateNakayamaStatement`. It applies to every section of
`EllipticTriple` and every transfer index \(B\) in the statement. The
splitting here concerns the extension in the endoscopic datum. The
quadratic tori are the norm-one tori of quadratic fields.

The argument adapts the [proof for general elliptic triples](../GaloisTransfer/SL2/SpecializationProof.md).
Forgetting the splitting on each representative gives access to the
calculations of outer groups. A section chooses representatives among
split triples, so the proof keeps the given section throughout the
matching and summation arguments.

## Coefficients of the selected representatives

`TransferIndex.splitCoefficients` uses the [split coefficient formula](../RegularCoefficientProof.md).
For a representative \(i\), a choice \(a\) on the ambient group and a
choice \(b\) on its endoscopic group, the formula gives the endoscopic
factor \(\tau(b)\) and coefficient
\[
  \frac{\tau(a)}{\tau(b)\,|\operatorname{Out}(i)|}.
\]
The [strong index theorem](StrongIndexProof.md) makes the map
`a.scToTorus` an isomorphism, so `groupTau_eq_one` gives \(\tau(a)=1\).
The equivalence `ExtensionDatum.splitOut` identifies the order in this
formula with that for `i.val.toGalois`. The class equivalences and pair
criteria in \(B\) still apply to each such triple. Hence
[`card_out_neutral` and `card_out_torus`](../GaloisTransfer/SL2/TransferCoefficient.md)
give orders \(1\) and \(2\), respectively. In the toral case the
nonidentity element exists because the Kottwitz group has order two.

For the identity representative, transport a maximal torus model of
SL₂ along the group isomorphism in \(B\). The composite of its covering
and derived inclusion remains an isomorphism, so \(\tau(b)=1\).
For a quadratic extension \(E\), transport the choice of the whole
norm-one torus. Its Galois action has kernel the subgroup fixing \(E\),
and its fixed dual has order two by `normOne_kottwitzGroup`.
Thus `groupTau_eq_two` gives \(\tau(b)=2\). Substitution gives the two
coefficients \(1\) and \(1/4\).

## Matching and torus evaluation

Write \(O_{t,c}=N.\mathrm{value}(f,t,c)\), \(v_t\) for the trace
volume, \(m_E\) for the covolume of the endoscopic group, and \(h_E\)
for its test function pulled back to the torus. For each regular \(z\),
`TransferIndex.splitTorusEvaluation` combines the
[torus orbital integral](TorusEvaluation.md) with the
[dual factor](TorusTau.md) of the representative's centralizer. The
stable orbital integral is \(m_E h_E(z)/2\), independently of matching.
The [normalization theorem](NormalizationProof.md) also identifies the
regular term with `N.elliptic f V` independently of matching.

At the unit of the Kottwitz group, `kappaOrbital_one` and normalization
give \(v_t\sum_c O_{t,c}/2\). At the nonidentity element,
`kappaOrbital_torus` gives \(v_t\sum_c\chi_z(c)O_{t,c}/2\) for the
quadratic sign in any determinant labels. This uses the global duality
hypothesis and regularity of the identity twisting. Matching therefore
gives the neutral equation and, after cancellation of the two factors
of \(1/2\), the torus equation. Conversely, any contributing class
lies in the range of `B.index` by `B.active`. Surjectivity of the class
equivalences and the pair criteria reduce matching to the two equations.
The [determinant theorem](DeterminantProof.md) supplies labels in the
toral case.

## Sums

The [orbital support theorem](OrbitalProof.md) gives finite support of
\((t,c)\mapsto O_{t,c}\). For matching tests the torus equation forces
\(U(E,z)=m_E h_E(z)\) to vanish off the inverse image of the projected
support under `I.tr`. Its fibres have size two, so \(U\) has finite
support. Reindexing the stable terms by the class equivalences now gives
half the weighted stable trace sum at the identity and
\(m_E\sum_z h_E(z)\) at \(E\). In the latter term the endoscopic factor
two cancels the denominator in the torus evaluation.

Apply [Labesse–Langlands](LabesseLanglandsProof.md) to `traceWeights`,
which has value \(v_t O_{t,c}\) over `I.cl t` and vanishes elsewhere.
Finite support on the trace coordinates gives summability. Relabelling
via `I.atPoint` and the torus equation identify its signed terms with
\(U\). The diagonal formula identifies its rational mass with the
weighted sum of diagonal orbital integrals. Its stable mass is
\(v_t\sum_c O_{t,c}\). This gives the claimed expansion of the regular
term. Finally, representatives outside the range of `B.index` have no
endoscopic classes. Restricting the endoscopic sum to that range and
separating `none` from `some E` gives the same expansion by the
coefficient calculation and the two stable term formulas.
