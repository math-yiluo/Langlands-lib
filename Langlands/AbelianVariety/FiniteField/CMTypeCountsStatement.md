# CM types with prescribed counts at the primes above a rational prime

Let \(L\) be a CM number field and fix an embedding \(\theta\) of \(\mathbb C\)
into an algebraic closure of \(\mathbb Q_p\). Let \(H_w\) be the fibre of
`harrisPrime p θ` at \(w\), the complex embeddings of \(L\) inducing the
prime \(w\) through \(\theta\). Complex conjugation takes \(H_w\) to
\(H_{\bar w}\) by `harrisPrime_conjugate`.

`Langlands.AbelianVariety.CMTypeCountsStatement` asserts that nonnegative
integers \(n_w\) satisfying \(n_w+n_{\bar w}=|H_w|\) at every \(w\mid p\)
can be realized as \(|\Phi\cap H_w|\) for a single CM type \(\Phi\) on \(L\).
When \(w=\bar w\), the condition requires exactly half the fibre. The values
of the function \(n\) at primes away from \(p\) are unrestricted and unused.

This is the selection of \(\Phi\) in J. Tate, *Classes d’isogénie des variétés
abéliennes sur un corps fini*, Exposé 352, §4, proof of Lemma 3, pp. 104–105,
following (12) and (13). A CM type selects one embedding in each conjugate
pair, as in (6) on p. 102. The use of complex embeddings transported by
\(\theta\) realizes the partition of the embeddings by the induced primes.
