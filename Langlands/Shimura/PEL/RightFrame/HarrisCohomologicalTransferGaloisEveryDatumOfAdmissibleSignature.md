# The Galois statement on every datum from the admissible-signature data

## Statement

`HarrisCohomologicalTransferGaloisEveryDatumOfAdmissibleSignatureStatement.{uV}`
is the implication

\[
\texttt{HarrisCohomologicalTransferGaloisEveryAdmissibleSignatureDatumStatement.\{uV\}}
\;\Longrightarrow\;
\texttt{HarrisCohomologicalTransferGaloisEveryDatumStatement.\{uV\}}.
\]

Both sides quantify over the Harris CM data in universe `0`: a totally real
field \(E\), a CM quadratic extension \(F/E\), an algebra \(A\) finite over
\(\mathbb Q\), the central simple unitary data `D` of rank \(n=r+1\), an
imaginary quadratic field \(L\) embedded in \(F\) with \(\tau_0 : L \to
\mathbb C\), and the signature charts `C` for the CM section determined by
\(\tau_0\). For each such datum they assert
`HarrisCohomologicalTransferGaloisStatement.{uV} D C`, with the Galois
representations in universe `uV`.

- The right-hand side,
  [`HarrisCohomologicalTransferGaloisEveryDatumStatement`](HarrisCohomologicalTransferGaloisStatement.md),
  asserts it on every datum.
- The left-hand side,
  [`HarrisCohomologicalTransferGaloisEveryAdmissibleSignatureDatumStatement`](HarrisCohomologicalTransferIndexGaloisReductionStatement.md),
  asserts it only on the data with \(3 \le r+1\) or with a real place
  `τ ≠ C.distinguished` of \(E\). This is the conclusion of
  `HarrisCohomologicalTransferIndexGaloisReductionStatement`.

The per-datum statement is the existence of the Galois representation of a
cohomological automorphic transfer (Clozel 1991, the proof of Théorème 5.3 and
§5.3; Kottwitz 1992, Theorem 1 and §6). Assume the instance
`CompactSpace (AdeleQuotient F)`, let `D` be a division algebra, and suppose
\(3 \le r+1\) or a real place other than the distinguished one exists. Then each cohomological transfer `πf`
of a cuspidal class `c`, with a vector fixed by the level and cohomological in
the middle degree, gives the following for every prime \(\ell\) and every
\(\iota_\ell : \mathbb C \simeq \overline{\mathbb Q}_\ell\): an \(a \ge 1\)
and a continuous representation of \(\operatorname{Gal}(\overline F/F)\) of
dimension \(a(r+1)\) associated with `c` in Clozel's arithmetic normalization
(`IsClozelAssociatedAt`).

## Provenance

This implication is derived from the form of
`HarrisCohomologicalTransferGaloisStatement`, not taken from a source. The
per-datum statement assumes the rank or signature alternative among its own
hypotheses, the same alternative under which the Library states Kottwitz's
real index tests (`KottwitzReal.HarrisKottwitzIndexRealTestsStatement`).
Restricting the quantification to the data that satisfy the alternative
therefore loses nothing: at every other datum the per-datum statement holds
vacuously. The implication lets the index-test reduction
`HarrisCohomologicalTransferIndexGaloisReductionStatement`, whose conclusion
is the restricted form, yield the Galois statement on every datum.

## Proof

`harrisCohomologicalTransferGaloisEveryDatum_of_admissibleSignature` proves the
statement at every universe `uV`. Assume the restricted form `h`, fix a datum
\((E, F, A, D, L, \tau_0, C)\) with its instances, and introduce the hypotheses
of `HarrisCohomologicalTransferGaloisStatement D C`: the compactness instance,
`hDiv : D.IsDivision` and the alternative `hAlt`. Then `h D C hAlt` is
`HarrisCohomologicalTransferGaloisStatement D C`. Applying it to `hDiv` and
`hAlt` (the compactness instance is found in the context) gives the remaining
goal, which quantifies over the cuspidal class, the transfer and the prime.
The proof uses only the three standard axioms that the imported definitions
already use.

## Sources

- L. Clozel, *Représentations galoisiennes associées aux représentations
  automorphes autoduales de GL(n)*, Publ. Math. IHÉS **73** (1991), the proof
  of Théorème 5.3 and §5.3 with Théorème 5.7, printed pp. 141–144.
  `clozel-1991-selfdual-galois`, SHA-256
  `9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`.
- R. E. Kottwitz, *On the λ-adic representations associated to some simple
  Shimura varieties*, Invent. Math. **108** (1992), Theorem 1 (printed
  p. 657) and §6. `kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
  `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
