# Choosing a CM type with prescribed local counts

`Langlands.AbelianVariety.cmTypeCounts` proves `CMTypeCountsStatement` by
separating fixed primes from pairs of distinct primes as in Tate, Exposé 352,
§4, proof of Lemma 3, pp. 104–105. Write \(H_w\) for the embeddings inducing
\(w\) through the specified embedding \(\theta\).

First, `cmTypeCounts_add_conjugate` shows that every CM type \(\Phi\) satisfies
\[
  |\Phi\cap H_w|+|\Phi\cap H_{\bar w}|=|H_w|.
\]
Indeed, the first summand counts the selected members of \(H_w\).
Conjugation identifies the remaining members bijectively with the selected
members of \(H_{\bar w}\), using `harrisPrime_conjugate` and the defining
condition of a CM type. The proof splits the fibre into the two subtypes
and adds their cardinalities.

For each \(w\mid p\), the assumed sum formula implies \(n_w\leq |H_w|\), so
choose a subset \(S_w\subseteq H_w\) of size \(n_w\). Set \(S_w=\varnothing\)
away from \(p\). Fix a linear order on the primes. When \(w<\bar w\), select
exactly \(S_w\) in \(H_w\), and select the conjugates of its complement in
\(H_{\bar w}\). At a fixed prime use the canonical CM type. These rules
select exactly one member of each conjugate pair and thus give a single
CM type. Its counts on the smaller primes hold by construction. The sum
formula then gives the counts on the larger primes by cancellation. At a
fixed prime both the chosen count and the prescribed count double to the
same fibre size, so they also agree.
