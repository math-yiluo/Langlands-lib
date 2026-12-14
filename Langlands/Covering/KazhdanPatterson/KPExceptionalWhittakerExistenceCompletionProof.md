# Corollary II.2.6 of Kazhdan–Patterson at finite completions

The source is D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
§II.2, Corollary II.2.6 (printed p. 127).

## Statement

`KPExceptionalWhittakerExistenceCompletionStatement` asserts Corollary II.2.6 at the finite
completions \(K_v\) of a totally complex number field \(K\) containing a primitive \(n\)-th
root of unity, for the Kazhdan–Patterson cover of \(\mathrm{GL}_{r+1}(K_v)\) built from the
Hilbert symbol of \(K_v\) or its inverse. The space of Whittaker functionals on the exceptional
representation \(V_0(\omega')\) is nonzero when
\(N = \)`kpFreeDotOrbitImageCount (r + 1) n c` is positive and has dimension \(1\) when
\(N = 1\). The page of the module `KPExceptionalWhittakerExistenceCompletionStatement` gives its
exact reading.

## Proof

`kpExceptionalWhittakerExistenceCompletion` proves the statement using global sections
finite under the archimedean compact subgroup. This restriction on the global sections
leaves the local quantifiers unchanged.

`kpExceptionalResidueKFinite` supplies the compact-finite residue properties.
The kernel comparison `kpExceptionalGlobalKernelKFinite` and continuation give local
factorization of the residue by
`kpExceptionalResidueLocalFactorizationKFinite_of_inputs`. With the nonvanishing of the
long intertwiner (`kpExceptionalLongIntertwinerNonvanishingKFinite`), they also give
nonvanishing of residues by `kpExceptionalResidueNonvanishingKFiniteReduction`. Applying
`kpThetaFiniteComponentKFiniteReduction` yields the finite-place isotypy of Theorem II.2.1.

With isotypy and the residue properties in hand,
`kpThetaSemilocalWhittakerRankOneKFinite_of_inputs` extends the spherical rank-one
result `kpThetaSphericalWhittakerRankOneKFinite` to the semilocal setting.
`kpThetaWhittakerCriteriaKFinite_of_inputs` combines semilocal rank one with the same
isotypy and residue properties to deduce the Whittaker criteria of Theorem II.2.5.

The final application of `kpExceptionalWhittakerExistenceCompletion_of_inputs` uses
the residue properties, isotypy, the Whittaker criteria and the nine imported theorems below.

| Statement | Theorem |
| --- | --- |
| `KPExceptionalWhittakerDimensionStatement` (Theorem I.3.5) | `kpExceptionalWhittakerDimension` |
| `KPEisensteinContinuationKFiniteStatement` | `kpEisensteinContinuationKFinite` |
| `KPFinitePlaceKernelGlobalizationStatement` | `kpFinitePlaceKernelGlobalization` |
| `KPNumberFieldCoverTopologyStatement` (adelic cover topologies compatible with given local splitting data at one finite place) | `kpNumberFieldCoverTopology` |
| `KPExceptionalGlobalizationStatement` (globalization of a local exceptional character) | `kpExceptionalGlobalization` |
| `KPExceptionalLocalComponentStatement` | `kpExceptionalLocalComponent` |
| `KPThetaLocalWhittakerStatement` | `kpThetaLocalWhittaker` |
| `Langlands.Global.HeckeCompletedLFunctionExistenceStatement` | `Langlands.Global.heckeCompletedLFunctionExistence_proof` |
| `KPExceptionalWhittakerInverseSymbolStatement` | `kpExceptionalWhittakerInverseSymbol` |

The page of the reduction module describes its hypotheses and the argument of Kazhdan and
Patterson that uses them.

