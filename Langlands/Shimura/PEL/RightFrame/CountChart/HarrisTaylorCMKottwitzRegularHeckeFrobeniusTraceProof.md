# Proof of the regular-support Hecke–Frobenius identity

`CountChart.cmHarrisKottwitzRegularHeckeFrobeniusTrace` proves the
[regular-support identity](HarrisTaylorCMKottwitzRegularHeckeFrobeniusTrace.md)
for every small level \(U\). Write \(x\) for the alternating geometric
Frobenius–Hecke trace in \(K_\lambda\), \(y_i\) for the trace there of
\(h_\lambda\circ f_j\) in degree \(i\), and \(z_i\) for its complex
automorphic counterpart on one copy. The proof compares the two formulas
\[
 n\iota(x)=|\ker^1(\mathbb Q,G)|\sum_i(-1)^i z_i,
 \qquad \iota(y_i)=|I|z_i.
\]
The two cardinalities agree for the chosen uniformization. The comparison
retains the full range \(0\le i\le 2(n-1)\) throughout.

## The first formula

`D.rank_gt_one` excludes zero, so one can write \(n=r+1\) as required by
the Matsushima trace theorem. Fix the auxiliary chart, place and finite
Hecke combination with `RightFrame.HasRegularSupportAt` at this level.
Use the finite exceptional set supplied by
[`cmHarrisKottwitzRegularSupportLefschetzAutomorphicTrace`](../HarrisTaylorCMKottwitzRegularLefschetzProof.md).
Its proof combines the regular geometric side and the automorphic
cohomology trace. All remaining choices come after this set. In particular,
the coefficient prime may be the auxiliary prime when it is different
from the comparison prime. No further primes are excluded.

The private lemma `regularMatching` supplies regular semisimple matching
on **all** unramified charts. It passes the two unramified similitude
theorems for regular matching and the regular unit through
`regularSimilitudeFundamentalLemmaOfCore`, takes its spherical conclusion,
and applies `regularSimilitudeSphericalFundamentalLemmaImpliesKottwitz`.
The application uses the given \(j>0\), chart, `T` and `B` themselves.
The count, matching and \(f_j=B.\mathrm{fj}\) thus all refer to
\(\theta\circ\mathrm{conj}\). Geometric Frobenius remains at \(v_\theta\).
For split rank three the physical factors with multiplicities \((2,1)\)
at \(\theta\) have count determinant valuations \((1,2)\) at \(j=1\), as
in the [frame conventions](../../../../../notes/harris/cm-frame-frobenius-conventions.md).
The proof makes no change of output place.

Compose `coefficientCompletionEmbedding` with `padicAlgClComplexEquiv`
to obtain \(\iota:K_\lambda\to\mathbb C\) and make \(\mathbb C\) a
\(K\)-algebra by restriction along \(K\to K_\lambda\). The theorem
`isIrreducible_act_of_algebraicClosure` transports irreducibility to this
complex realization of \(\rho\). For its central character and a Haar
measure on the norm-one group, use the second test \(f_2\) of
[`harrisKottwitzIndexRealTests`](../../HarrisKottwitzIndexRealTestsProof.md).
Under the rank or signature alternative, the unscaled Euler–Poincaré
orbital calculation counts the coefficient trace once for each of \(n\)
diagonal orders. The second test incorporates the factor \(1/n\). It has
the required stable orbital values, and its trace on each representation
with inverse central character is the Euler–Poincaré characteristic divided
by \(n\). Use the constant family on `Fin 1`. Its average equals \(f_2\).
Thus the family size in the Lefschetz theorem is one and the positive
trace denominator \(N\) is \(n\). Restrict the stable orbital values to
regular semisimple elements and apply that theorem to obtain the first formula.

## Matching the copies in the second formula

Take the specific uniformization `cmHarrisComplexUniformizationOfInputs`
with the inputs of [`cmHarrisComplexUniformization`](../../HarrisComplexUniformizationProof.md).
The pointed period comparison has index \(I=\texttt{HarrisRegularFormClasses}\ D\),
which the passage to homeomorphisms preserves. Under division,
[`D.card_harrisRegularFormClasses C hdiv`](../../HarrisRegularFormHasseKernel.md)
identifies its size with `Nat.card (NumberFieldHasseKernel ℚ D.rationalGroupScheme)`.
This is the external Hasse factor in the first formula.

Apply [`cmHarrisTowerFixedHeckeLocalTrace_eq_card_mul`](../HarrisTaylorCMKottwitzMatsushimaTrace.md)
in every degree with that uniformization, `cmHarrisLambdaBettiNaturality`
and `cmHarrisBettiTowerMatsushima`. The scalar compatibility of \(\iota\)
is definitional. Naturality identifies the Hecke action on the fixed vectors
through Betti comparison, then complex scalar extension and Matsushima
identify the trace with the sum over \(I\) of the traces on the fixed
vectors in the direct sum over positive real scalar characters. Each term
is \(z_i\) from `quotientDirectSumHeckeLocalOperator`, with the same level
splitting, finite combination and rational local operator \(B.\mathrm{fj}\)
as in the first formula. In both, the local operator acts first.

Finally `transferTrace` distributes the Hasse cardinal over the finite sum,
uses the equality of cardinalities and the individual trace formulas,
and applies injectivity of \(\iota\) to recover the equality over \(K_\lambda\).
No division by the Hasse cardinal occurs. Neither spectral isolation nor
weight separation enters this argument. `HarrisTaylorCMKottwitzTraceSidesReduction`
supplies the irreducibility lemma, and `HarrisKottwitzHaarScaling` supplies
the Haar measure. The trace comparison used here has regular support and
the conjugated count datum throughout.

## Sources

The derivation combines Kottwitz, *On the λ-adic representations associated
to some simple Shimura varieties*, Invent. Math. 108 (1992), pp. 655–656,
659–663, Lemma 3.2 and (5.1)–(5.3), `kottwitz-1992-lambda-adic-simple-shimura`
(SHA-256 `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`),
with the external multiplicity in Kottwitz, *Points on some Shimura varieties
over finite fields*, JAMS 5 (1992), §19, pp. 441–442, (19.5)–(19.6),
`kottwitz-1992-points-shimura-finite-fields`
(SHA-256 `c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`),
and the complex uniformization in Harris–Taylor, *The Geometry and Cohomology
of Some Simple Shimura Varieties* (2001), III.1, pp. 91–92,
`harris-taylor-2001-geometry-cohomology-simple-shimura`
(SHA-256 `5be28164b61d6f6cc28dd9e6b990d669504f3470860b230ebbc97e3da10af56b`).
