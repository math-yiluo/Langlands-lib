# The Galois representation of a cohomological transfer from the real index tests

`HarrisKottwitzIndexRealTestsEveryDatumStatement` quantifies
`KottwitzReal.HarrisKottwitzIndexRealTestsStatement` over the Harris CM data in
universe `0` and their finite-dimensional algebraic coefficients over an
embedded coefficient field. The local statement uses irreducible
coefficients and the alternative \(3 \le n\) or the existence of a real
embedding other than the distinguished embedding. Its second test function
has the prescribed stable orbital values on semisimple elements and trace
\(\operatorname{EP}/n\) for representations with the inverse central character
of the coefficient.

`HarrisCohomologicalTransferGaloisEveryAdmissibleSignatureDatumStatement`
quantifies `HarrisCohomologicalTransferGaloisStatement` over data of rank
\(n=r+1\) satisfying that alternative. The per-datum statement gives, for each
cohomological transfer and each choice of \(\ell\) and
\(\mathbb C \simeq \overline{\mathbb Q}_\ell\), a continuous Galois
representation of dimension \(a(r+1)\), with \(a>0\), and the Euler identities
encoded by `IsClozelAssociatedAt`.

`HarrisCohomologicalTransferIndexGaloisReductionStatement` is the implication
to this restricted conclusion. It assumes divisional representability, the
regular-support Lefschetz trace comparison, level purity, automorphic
isolation, the index tests, regular stable orbital matching, the bounded
isolated-trace lemma, and the arithmetic normalization. It is the index-test
form of the reduction in
[`HarrisCohomologicalTransferGaloisReductionStatement`](HarrisCohomologicalTransferGaloisReductionStatement.md).
The second index test supplies the average of a one-element family for the
Lefschetz comparison, with denominator \(N=n\). Its semisimple orbital values
restrict to the regular semisimple points.

## Sources

- R. E. Kottwitz, *On the λ-adic representations associated to some simple
  Shimura varieties*, Invent. Math. **108** (1992), §§5–6, printed
  pp. 661–664. Equation (5.4) uses the real trace in the comparison.
  `kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
  `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
- L. Clozel, *Représentations galoisiennes associées aux représentations
  automorphes autoduales de GL(n)*, Publ. Math. IHÉS **73** (1991),
  (5.29)–(5.31) and §5.3, printed pp. 141–144, for the arithmetic
  normalization and Galois conclusion. `clozel-1991-selfdual-galois`,
  SHA-256 `9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`.
