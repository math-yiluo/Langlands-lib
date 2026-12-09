# The regular count test on the Harris CM tower

`KottwitzTriple.ofInverseOpposite` sends the rational, away and extension
entries from the opposite point groups to the ordinary groups by inverse-unop.
This is the multiplicative transport that sends the lattice representative
at \(p^{-1}\) to the representative at \(p\). It preserves the order of the
cyclic norm. The inverse direction on the away Hecke label is the transporter
`g ↦ op g⁻¹`. In the ordinary group the away test and character are the
ordinary double-coset combination and the trace of the chosen coefficient
representation, as in `HarrisKottwitzPointCount`. These conventions implement
the lattice, fixed-point correspondence and stalk calculation of Kottwitz,
*Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc.
**5** (1992), §§6 and 16, printed pp. 392–393 and 430–434, and
(19.2)–(19.5), printed pp. 441–442.

`FrobeniusExtension.IsIdentification` expresses equality of the extension
degrees and compatibility with the chosen embeddings in
\(\overline{\mathbf Q}_p\). The arithmetic Frobenius in each realization is
the restriction of the same automorphism under its embedding, so such an
identification intertwines the twists. `KottwitzTriple.mapExtension` implements
scalar transport of the twisted entry by the induced isomorphism of groups.
The rational and away entries are already in the ordinary group.

`countReflexEmbedding` and `countReflexExponent` give the datum at
\(\theta\circ\mathrm{conj}\) with exponent \(f_{v_c}j/d_c\), where \(v_c\)
is the count place and \(d_c\) the local cocharacter degree. This yields
extension degree \(f_{v_c}j\) by `harrisReflexExtensionDegree`.
In the common Harris rank range, the exponent is \(j\). The generic
geometric Frobenius is at \(v_\theta\); the local twisted test uses the
arithmetic generator of its unramified extension.
Kottwitz uses these kinds of Frobenius respectively in
*On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. **108** (1992), §1, p. 656, and §5, pp. 661–662.

## The regular sums

`CMHarrisKottwitzRegularCountTestComparisonStatement` equates the right side
of `HarrisKottwitzRegularPointCountStatement` with
\(\lvert\ker^1(\mathbf Q,G)\rvert\,\Gamma.\mathrm{value}\). The count sum
has finite support among the regular elliptic Frobenius triple classes.
It uses `RegularTripleOrbitalData.term`, which includes the relative Hasse
multiplicity, the finite centralizer covolume, the away and twisted orbital
integrals, and the coefficient trace at the ordinary rational entry.

For `CMHarrisKottwitzRegularSupportLefschetzGeometricSideStatement`, the
finite test is the convolution with the spherical transfer `B.fj` of
`T.phi` at the conjugated embedding. In the common rank range,
`localDegree_eq_inertiaDegree_harrisCM` identifies the count exponent with
the target exponent \(j\). The comparison uses one realization `T` of that
datum. The generic geometric Frobenius stays at \(v_\theta\).
`awayHeckeLabel` inserts each ordinary away label with component \(1\) at
\(p\) by the finite adelic splitting. The convolution uses these labels
with the same weights as `awayHeckeCombinationTest`. Its real test is
the packet average for the same coefficient representation.

The split ordinary level determines the normalized finite product Haar
from the measures of mass one on the hyperspecial and away subgroups.
The Haar on the extension group gives its hyperspecial subgroup mass one.
For each rational stable class the comparison uses one
`RegularStableCentralizerMeasures`. Its two finite factors map by
`RegularCentralizerTransport.pointsContinuousEquiv` to the finite
centralizer Haar of each triple. Its real and finite product maps to the
centralizer Haar of each regular geometric representative by
`RegularCentralizerTransport.adelicEquiv`. The orbital quotients and the
quotients by rational points use the compatible measures in the two sum
definitions, with counting measure on the rational diagonal.

The covolume regrouping in `HarrisKottwitzRegularGeometricSideStatement`
pairs the real centralizer mass with the regular elliptic real orbital
value, leaving the coefficient trace and finite covolume. Regular
stable orbital matching at \(p\) replaces the grouped twisted orbital
integrals of `T.phi` with the stable orbital integral of `B.fj`. This
gives the comparison of sums from JAMS (19.2)–(19.5), pp. 441–442, and
Invent. Math. Lemmas 3.1 and 4.1 and (5.1)–(5.2), pp. 658–663.

[Calculation of both test functions and the regular sum](../../../../notes/harris/kottwitz-count-target-test-comparison.md)
