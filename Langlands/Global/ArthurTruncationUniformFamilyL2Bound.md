# A uniform \(L^2\) bound from Arthur's family estimate

`Langlands.Global.ArthurTruncation.NormOneTruncationFamilyUniformL2BoundStatement`
fixes compact Iwasawa data, an archimedean norm-one Lie atlas, a matrix
height of positive matrix size, a truncation parameter, and a Haar
measure on \(G(\mathbb A)^1\). It assumes Arthur's fixed-level family
estimate and preservation of locally bounded measurable left
\(G(F)\)-invariant functions at that truncation parameter. The family
has a common open compact finite level and is smooth in the
archimedean variables. One real exponent and one constant for each
differential word bound the weighted derivatives of all its members.

The result gives `MemLp` with exponent \(2\) and one bound for the
integrals of the squared norms of the truncated functions on
\(G(F)\backslash G(\mathbb A)^1\), with the quotient of the supplied
Haar measure. The estimate applies to each family member separately,
so the family index in this statement is an arbitrary type.

## Source

Arthur, *An introduction to the trace formula* (2005), §13, printed
pp. 70–71 (PDF pp. 82–83), defines uniform temperedness and states
Proposition 13.2(b), formulas (13.5)–(13.6), over \(\mathbb Q\). It bounds
the integral of the absolute value of the truncations by an integral
of finitely many weighted derivatives on a common finite level.
Here the Library's number-field predicate `IsNormOneFamilyEstimate`
supplies that estimate for the fixed data. The one-point
specialization and finite quotient volume give the square-integrability
consequence. The registered source is
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura` with SHA-256
`88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`.

## Lean proof

`normOneTruncationFamilyUniformL2Bound` uses `iwasawaSiegelCovering` for
the given compact subgroup. In the fixed-level estimate on this
Siegel set, take decay exponent \(1\) and growth exponent
\(n_0=\lceil p\rceil_+ +1\), where \(p\) is the common growth exponent.
The estimate provides a finite list of differential words and a
constant. Applying it to each input over a one-point measure space
keeps both fixed. The height is bounded below by a positive number
by `exists_pos_le_adelicSourceNorm`. This bounds \(H^{p-n_0}\) on the
group, and hence bounds the sum of weighted derivatives uniformly
over the family. Dividing by the height on the Siegel set gives a
common bound \(M_0\) for the norm of the truncations there.

The truncations are measurable and left rational invariant by
`normOneTruncation_locallyBounded`. For regular truncation parameters,
the preservation hypothesis used by that theorem is supplied by
`truncationSelfAdjoint`. A norm-one point and a Siegel representative
of its rational coset both lie in the norm-one group. Invariance
therefore extends \(M_0\) to all points of the norm-one group, and
`measurable_out_of_invariant_complex` gives measurable quotient
functions.

Uniqueness of Haar measure identifies the supplied measure with a
finite scalar multiple of the canonical norm-one Haar measure.
The same scalar relates their discrete quotient measures, so
`isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive`
gives finiteness for the supplied normalization. The uniform bound
implies `MemLp` and bounds the integral of the squared norm by
\(M_0^2\) times the quotient volume.
