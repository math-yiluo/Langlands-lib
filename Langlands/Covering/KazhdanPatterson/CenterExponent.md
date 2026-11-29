# The power exponent of the scalar center

For a positive covering degree \(n\) and integer twist \(c\),
`scalarCenterExponent n r c` is \(n/\gcd(n,r-1+2rc)\).
With the diagonal pairing and Hilbert radical hypotheses of
`cover_mem_center_iff_scalar_power`, a primitive \(n\)-th root of unity
gives the description of the center as the preimage of scalar matrices
whose scalar is a `scalarCenterExponent n r c`-th power.

For the finite-power calculation, put \(g=\gcd(n,k)\) and \(m=n/g\).
If \(a^k=b^n\), Bézout's identity gives \(a^g=v^n\) for a product \(v\)
of powers of \(a\) and \(b\). Then \(a/v^m\) is a \(g\)-th root of unity.
The \(m\)-th power of a primitive \(n\)-th root generates the \(g\)-th
roots, so \(a/v^m\) is an \(m\)-th power. Conversely, \(a=u^m\)
implies \(a^k=(u^{k/g})^n\). The proof allows any integer \(k\),
including zero and negative exponents.

Chinta and Offen, *A metaplectic Casselman–Shalika formula for
\(\mathrm{GL}_r\)*, §2.1, Lemma 1, printed pp. 410–411 (PDF pp. 9–10),
make this power conversion with \(k=2rc+r-1\). Kazhdan and Patterson,
*Metaplectic forms*, Proposition 0.1.1, printed p. 42 (PDF p. 9),
give the original scalar condition.
[Chinta–Offen](https://doi.org/10.1353/ajm.2013.0013),
[Kazhdan–Patterson](https://doi.org/10.1007/BF02698770)
