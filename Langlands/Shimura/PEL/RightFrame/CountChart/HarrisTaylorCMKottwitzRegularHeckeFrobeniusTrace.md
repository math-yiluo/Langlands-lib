# Regular support and the Hecke–Frobenius trace on the Harris CM tower

`CountChart.CMHarrisKottwitzRegularHeckeFrobeniusTraceStatement` compares two
traces in the coefficient completion. It is a derived form of Kottwitz's
comparison through (5.3), with the regular support and count convention of
[the regular Lefschetz formula](../HarrisTaylorCMKottwitzRegularLefschetz.md).

## The test and the equality

Take the Harris CM data `D, C` with division algebra `A` and either
\(3\le n\) or a second real place of the totally real field. The tower
parameters include the representability, duality and rigidity data used to
define its cohomology. The coefficient representation \(\rho\) on the finite
dimensional \(K\)-space \(W\) is irreducible over \(\bar K\). Fix any small
level \(U\). Under the ordinary action on right frames by
\(g\mapsto\operatorname{op}(g^{-1})\), its ordinary level is
\(K_U=(\mathrm{inverseOpposite}\ U.\mathrm{obj}).\mathrm{subgroup}\).
For a prime \(q_0\), chart \(c_q\) and place \(w\mid q_0\) of the CM field \(F\), take
\[
h=\sum_{g\in s} c(g)[K_U g K_U], \qquad c(g)\in K .
\]
The hypothesis `RightFrame.HasRegularSupportAt D U q₀ cq w s c` requires
separability of the matrix characteristic polynomial at \(w\) throughout
each double coset with nonzero coefficient. This concerns the support of
\(h\). The highest weight of \(\rho\) can be singular. There is no hypothesis
on occurrence of an automorphic representation. At a refinement one takes
the smaller level as \(U\) and checks regular support there.

There is a finite set \(S\) of rational primes for these data. Take any
\(p_0\notin S\) unramified in \(F\), any unramified chart \(c'\) and any
splitting `hsplit` of \(K_U\) as the chart level \(L_p\) times the away level
\(K^{p_0}\). For every \(\theta:\mathbb C\to\overline{\mathbb Q}_{p_0}\),
\(j>0\), and spherical base change \(B\) for a test datum
`T : KottwitzLocal.TestDatum c' (θ.comp (starRingEnd ℂ)) C.hodgeFunction j`,
put \(f_j=B.\mathrm{fj}\). For every coefficient place \(\lambda\mid\ell\)
with \(\ell\ne p_0\) and the indicated derived categories, one has in \(K_\lambda\)
\[
n\sum_{i=0}^{2(n-1)}(-1)^i\operatorname{tr}
 (h_\lambda\circ\Phi_{v_\theta}^j\mid N^i_\lambda)
=\sum_{i=0}^{2(n-1)}(-1)^i\operatorname{tr}
 (h_\lambda\circ f_j\mid N^i_\lambda).
\]
Here \(N^i_\lambda\) consists of the \(K_U\)-fixed vectors in degree \(i\)
of the tower. `cmHarrisTowerFixedHeckeGaloisTrace` uses the chosen lift
of geometric Frobenius at the place selected by \(\theta\) and the
distinguished CM embedding. `RightFrame.cmHarrisTowerFixedHeckeLocalTrace`
uses the rational local Hecke operator via the local inclusion into the
finite adeles and the indicated splitting, with the level unit of volume one.
The coefficients of \(h\) map by \(K\to K_\lambda\) on both sides. The set
\(S\) precedes every choice from \(p_0\) onwards, including the power and
coefficient place. There is no matching premise.

## Normalizations and derivation

[The normalized reflex map](../../HarrisHodgeTraceNormalization.md) includes
CM conjugation, in accordance with the central Lie trace in [HT], III.1.2(3).
The [generic fibre](../../HarrisKottwitzGenericFibre.md) and
[`harrisPlace_conjugatedBase`](../../HarrisKottwitzPointCountGeometry.md)
identify the place at \(\theta_c=\theta\circ\mathrm{conj}\) on the count
trait with \(v_\theta\) on the generic tower. Under the signature alternative,
`localDegree_eq_inertiaDegree_harrisCM` identifies the local reflex degree
with the residue degree at the count place. Conjugate places have the same
residue degree, so the count datum uses the original exponent \(j\).

For example take split rank three, \(j=1\), with fixed factors
\((w,\bar w)\) above the counting prime and multiplicities \((2,1)\) in
that order at \(\theta\). At each fixed factor the embedding label at
\(\theta_c\) is the conjugate of its label at \(\theta\). Hence the
ordinary count representatives are \((d_1,d_2)\), where
\(d_a=\operatorname{diag}(p_0 I_a,I_{3-a})\). The determinant valuations
are \((1,2)\), unchanged by multiplication by integral units. The multiplier
has valuation one. This checks the local input to \(B\) while the generic
Frobenius stays at \(v_\theta\). See the
[comparison of count tests](../../../../../notes/harris/kottwitz-count-target-test-comparison.md).

The real trace in [Inv], Lemma 3.2, divides the Euler–Poincaré
characteristic by \(N\). The [Harris index tests](../../HarrisKottwitzIndexRealTests.md)
supply the second test with denominator \(n\) under the signature alternative.
It can be used as a singleton average. At regular support the matching in
[Inv], pp. 662–663, is needed only at regular semisimple elements, for the
very datum used in the point count. The regular Lefschetz comparison then
gives \(n\) times the embedded left alternating sum as the alternating
automorphic trace of one copy multiplied by \(|\ker^1(\mathbb Q,G)|\).
This factor occurs in [JAMS], (19.5). It is also the number of copies in
[HT], p. 92, so [the Matsushima trace comparison](../HarrisTaylorCMKottwitzMatsushimaTrace.md)
recovers the right side with the same factor. This module states the resulting
equality before projection onto any finite part.

## Sources

- [Inv] R. Kottwitz, *On the λ-adic representations associated to some simple
  Shimura varieties*, Invent. Math. 108 (1992), pp. 654–657, 659–663, especially
  Lemma 3.2, (4.1) and (5.1)–(5.3). `kottwitz-1992-lambda-adic-simple-shimura`,
  SHA-256 `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
- [JAMS] R. Kottwitz, *Points on some Shimura varieties over finite fields*,
  J. Amer. Math. Soc. 5 (1992), §§5–6, pp. 390–392, §16, pp. 430–431, 433–434,
  §19, (19.2)–(19.6) and the correction on pp. 441–442.
  `kottwitz-1992-points-shimura-finite-fields`,
  SHA-256 `c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`.
- [HT] M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple
  Shimura Varieties* (2001), III.1–2, pp. 90–96, especially Lemma III.1.2(3),
  the level action on p. 91 and uniformization on p. 92.
  `harris-taylor-2001-geometry-cohomology-simple-shimura`,
  SHA-256 `5be28164b61d6f6cc28dd9e6b990d669504f3470860b230ebbc97e3da10af56b`.
