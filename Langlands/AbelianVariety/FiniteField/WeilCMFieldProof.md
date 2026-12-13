# Constructing a CM field with controlled residue degrees

`Langlands.AbelianVariety.weilCMField` proves `WeilCMFieldStatement`.
Let \(q=p^a\), \(b=3a\), and \(n=p^b-1\). Then \(n>2\), including when
\(p=2\) and \(a=1\). Take the splitting field \(K\) in \(\mathbb C\) of
\[
  \operatorname{minpoly}_{\mathbb Q}(\alpha)(X)\,(X^n-1).
\]
It contains \(\alpha\) and a primitive \(n\)-th root of unity \(\zeta\).
The cyclotomic subfield \(\mathbb Q(\zeta)\) makes \(K\) totally complex.

To prove that \(K\) is CM, choose the automorphism \(c\) giving complex
conjugation for the inclusion of \(K\) in \(\mathbb C\). For each generating
root \(x\) of the product, there is an integer \(m\) such that
\(\psi(x)\overline{\psi(x)}=m\) for every embedding \(\psi\).
For the first factor this follows from the Weil condition with \(m=q\),
and for the second it follows from \(\psi(x)^n=1\) with \(m=1\).
The inclusion gives \(x c(x)=m\) in \(K\), so applying \(\psi\) and cancelling
\(\psi(x)\) gives \(\psi(c(x))=\overline{\psi(x)}\). The embeddings agree on
the generators, hence on the entire field. The Galois CM criterion
`NumberField.IsCMField.of_forall_isConj` now applies. This argument also
covers real Weil numbers.

At any prime \(w\) above \(p\) with residue degree \(f\), the absolute norm
\(p^f\) is coprime to \(n\). By `IsPrimitiveRoot.idealQuotient_mk`, the
reduction of \(\zeta\) still has order \(n\). Thus \(p^b-1\) divides
\(p^f-1\). The remainder is \(p^{f\bmod b}-1\), which can vanish only when
\(b\mid f\). In particular \(a\mid f\), as required for the local counts
motivating the statement.
