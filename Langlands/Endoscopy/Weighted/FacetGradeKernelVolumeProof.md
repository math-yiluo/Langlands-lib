# Position independence of the normalized grade-kernel volume

`Langlands.Endoscopy.Weighted.Facet.gradeKernelVolume` proves
`GradeKernelVolumeStatement` of `FacetHeightLawInputs`. Fix the realized
normalized chart, base model and coordinates under the rank and residue
characteristic hypotheses of that statement. At a position \(z\), write
\(V_z\) for the grade-kernel mass with respect to the group Haar measure
of the base model and \(n_z\) for the cardinality of `t.grade z 0`.
Write \(L_z\) and \(S_z\) for the weak and strict depth-zero Lie lattices.

The proof applies `gradeKernelVolume_of_inputs` of
`FacetGradeKernelVolumeReduction` to two results.

* `latticeMassProduct` of `FacetLatticeMassProductProof` makes
  \(\nu(L_z)\nu(S_z)\) independent of \(z\) for every additive Haar
  measure \(\nu\) on the rational Lie algebra.
* `gradeKernelLieMass` of `FacetGradeKernelLieMassProof` supplies, for
  the given pair \(z,z'\), such a measure with
  \(V_z\nu(S_{z'})=V_{z'}\nu(S_z)\). This comparison uses relative
  indices of grade kernels and strict lattices along short steps.

For this same measure put \(a_z=\nu(S_z)\). The reduction identifies
\(L_z/S_z\) with the finite depth-zero grade, so \(\nu(L_z)=n_z a_z\).
The first result gives \(n_z a_z^2=n_{z'} a_{z'}^2\). The strict lattices
are compact and open, so their masses are finite and positive. Taking
square roots gives \(\sqrt{n_z}a_z=\sqrt{n_{z'}}a_{z'}\). Combining
this with the second result and cancelling \(a_z a_{z'}\) yields
\[
V_z\sqrt{n_z}=V_{z'}\sqrt{n_{z'}}.
\]
Both comparisons apply to arbitrary `Transport.Position` points.
In particular, the argument imposes no restriction on the denominators
of the two positions.
