# Reduction of archimedean constituent uniqueness to Harish-Chandra irreducibility

`ClosedIrreducibleArchimedeanConstituentReductionStatement D C` is the implication from
`HarrisUnitaryKFiniteIrreducibilityStatement` to
`ClosedIrreducibleArchimedeanConstituentUniquenessStatement D C`.
`closedIrreducibleArchimedeanConstituentReduction` proves the implication for every central simple
unitary datum `D` and family of Harris signature charts `C` in the uniqueness statement. The
premise says that a nonzero \(K_{0,\infty}\)-stable subspace of \(K_{0,\infty}\)-finite vectors,
stable under differentiation along the tangent curves of the Harris matrix group, contains
every \(K_{0,\infty}\)-finite vector of a strongly continuous irreducible unitary representation.
The [premise](HarrisUnitaryKFiniteIrreducibilityStatement.md) and
[conclusion](ClosedIrreducibleArchimedeanConstituentStatement.md) give the literature provenance
for their respective statements.

## The irreducible representation of the infinite factor

The adelic splitting `Langlands.TraceFormula.RestrictedTensor.exists_ofInfinite_split` writes every adele as the product of its infinite component and a finite
adele commuting with the infinite factor. The rational group scheme has one archimedean place
over \(\mathbb Q\). The maps `ofInfinite` and `infinite`, together with the signature charts,
identify `unitaryArchimedeanAdelic` as the composite of a surjection from the Harris matrix group
to the infinite factor and the inclusion of that factor. On the closed irreducible summand
\(T_0\), the restricted infinite-factor action is unitary with continuous orbits.
`infiniteFactorOccurrence` gives a nonzero closed irreducible subspace \(W\) for this action.
Surjectivity of the chart map to the infinite factor gives irreducibility on \(W\) for the
pulled-back action of the Harris matrix group.

## Realizing both modules in \(W\)

The inclusion \(W\hookrightarrow T_0\) is a nonzero bounded intertwiner for the infinite factor.
`span_boundedIntertwiners_eq_top` shows that the ranges of all such intertwiners have dense
linear span in \(T_0\). For any nonzero vector \(x\) in \(T_0\), some intertwiner has adjoint
nonzero on \(x\), since otherwise \(x\) would be orthogonal to that dense span. Unitarity makes
the adjoint an intertwiner from \(T_0\) to \(W\). For each embedded module, the proof chooses a
nonzero vector \(x\) in its image and composes its embedding with the orthogonal projection
onto \(T_0\) and this adjoint. The resulting map to \(W\) is nonzero and \(K_{0,\infty}\)-equivariant.
The derivative along a tangent curve passes through the composition of bounded linear maps.

The differentiability of one nonzero image vector along all zero-tangent curves gives
continuity of its orbit at the identity. If continuity fails, one can pick group elements
whose orbit values lie outside a fixed neighborhood and whose matrix entries differ from the
identity by at most \(4^{-j}\). Taking these values at \(t=2^{-j}\) and the identity elsewhere
defines a curve whose entries have derivative zero at the origin. Its orbit would fail to be
continuous at zero. Translation extends continuity of this orbit to the whole group.
Vectors with continuous orbits form a closed invariant subspace because the action preserves
norms. Irreducibility of \(W\) then gives continuity for every orbit.

## Identifying the images and Lie algebra actions

The kernel of each map into \(W\) is stable under \(K_{0,\infty}\). Differentiating along
one-parameter curves in the real form shows that the kernel is stable under the real Lie
algebra. Complex linearity extends the calculation to the complex Lie algebra, with the
zero-rank case covered by its vanishing. Irreducibility and nonvanishing make each map
injective. Each image consists of \(K_{0,\infty}\)-finite vectors and is stable under
differentiation along the tangent curves. The Harish-Chandra premise gives equality of each
image with the \(K_{0,\infty}\)-finite vectors of \(W\).

The proof composes the linear equivalences onto these equal images to obtain a
\(K_{0,\infty}\)-equivariant isomorphism. The derivatives along one-parameter curves are unique,
so the isomorphism also intertwines the real Lie algebra actions. The same extension from
the real form gives equivariance for the complex Lie algebra.
