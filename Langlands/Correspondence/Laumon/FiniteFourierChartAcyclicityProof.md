# Acyclicity of the Fourier kernel on the finite chart

`finiteFourierChartAcyclicity` proves `FiniteFourierChartAcyclicityStatement` of
`Langlands.Correspondence.Laumon.KernelAcyclicity` in universe `u`. Take a finite field
`k`, a prime `ℓ ≠ char k`, a character `ψ`, a finite extension `κ/k`, a branch `a ∈ κ` and
a bounded constructible `ℚ̄_ℓ`-complex `K` on the affine line. Restricted to the open
`A × s̄_a` of the geometric special fibre of the finite chart, the vanishing cycles of the
shifted Fourier kernel are zero. This is Laumon (1987), (2.3.2.1)(i), printed p. 160.
Laumon derives it from SGA 4½, *Th. finitude*, Corollaire 2.16 (printed p. 243).

The proof is one application of an implication:

- `finiteFourierChartAcyclicityReduction`
  (`Langlands.Correspondence.Laumon.FiniteFourierChartAcyclicityReduction`) proves
  `FiniteFourierChartAcyclicityReductionStatement`, which says that
  `AffineLineConstantFamilySpecializationStatement` implies
  `FiniteFourierChartAcyclicityStatement`. The proof restricts to the affine part of the
  chart by open exchange. It identifies the restricted kernel with the shift of the pullback
  of `K` tensored with the dualizable Artin–Schreier factor. Specialization is compatible
  with shifts and with tensoring by a dualizable object.
- `affineLineConstantFamilySpecialization`
  (`Langlands.Correspondence.Laumon.AffineLineConstantFamilySpecializationProof`) proves
  `AffineLineConstantFamilySpecializationStatement`. For the constant affine-line family
  over the end trait of `κ`, it shows that specialization is invertible for the pullback of
  every bounded constructible complex. The proof extends the complex by zero to the
  projective line and follows Deligne's argument for Lemme 2.15 of *Th. finitude*.

Both theorems are stated in the same universe `u`. The derived categories are the
ones selected in `KernelAcyclicity`, so the premise has exactly the type that the
implication requires.
