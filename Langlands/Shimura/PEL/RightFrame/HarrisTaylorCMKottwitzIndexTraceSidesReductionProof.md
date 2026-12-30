# Proof of the matched Harris Hecke–Frobenius trace from the index tests

> **Conditional reduction.** The earlier CM chart in this reduction requires a separate justification. Keep all premises explicit. For a trace at `vθ` on the normalized tower the right-frame test has index `θ.comp (starRingEnd ℂ)`. See [CM place and frame conventions](../../../../notes/harris/cm-frame-frobenius-conventions.md).

`cmHarrisKottwitzMatchedHeckeFrobeniusTraceIndexReduction` proves
`CMHarrisKottwitzMatchedHeckeFrobeniusTraceIndexReductionStatement`.
It takes the finite exceptional set of primes from the geometric hypothesis.
For each allowed choice of the local test and coefficient place, the chosen
embedding \(\iota:K_\lambda\to\mathbb C\) induces the complex algebra
structure on the coefficient field. Absolute irreducibility of the
coefficient then gives irreducibility over \(\mathbb C\).

At a Haar measure on the norm-one group, take the second index test
\(f_2\). The proof presents it to the two trace sides as the constant family
indexed by `Fin 1` and rewrites its average to \(f_2\). The geometric side
uses its stable orbital values and gives a common Haar measure and
geometric term \(\Gamma\). The spectral side uses the same measure, \(\Gamma\),
and stable orbital values, with the Euler–Poincaré trace of \(f_2\) at the
parameter \(N=n>0\).

If \(L\) is the alternating Hecke–Frobenius trace and \(H\) the alternating
matched Hecke trace, the two equalities are
\(\iota(L)=|\ker^1(\mathbb Q,G)|\Gamma\) and
\(\iota(H)=n\,|\ker^1(\mathbb Q,G)|\Gamma\). Injectivity of \(\iota\)
and the ring homomorphism laws give \(nL=H\) over \(K_\lambda\).

## Source

R. Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), 653–665. Lemmas 3.1–3.2, printed p. 659,
give the shared stable orbital values of the signed test and the average,
and the normalized Euler–Poincaré trace of the average. Equations (5.2)
and (5.3), printed p. 663, use the signed test, and the passage following
(5.4) invokes Lemma 4.2 to compare the automorphic traces. Here the two
trace sides can use the singleton family with member \(f_2\) because
the index-tests hypothesis gives it both required real-place properties.
Source ID `kottwitz-1992-lambda-adic-simple-shimura`.
File `Kottwitz--On the lambda-adic representations associated to some simple Shimura varieties--1992.pdf`.
SHA256 `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
