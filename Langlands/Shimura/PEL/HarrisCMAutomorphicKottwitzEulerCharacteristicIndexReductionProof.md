# Proof of Euler–Poincaré integrality from the Harris index tests

`cmHarrisAutomorphicKottwitzEulerCharacteristicIndexReduction` proves
`CMHarrisAutomorphicKottwitzEulerCharacteristicIndexReductionStatement`.
Let `J` be the level and let `π_f` be the finite part over the coefficient
field. If the complexified `π_f` has zero `J`-fixed space, the Hecke-linear
maps out of that space are all zero, so the proof takes the integer to be
zero. Otherwise it uses scalar extension of fixed vectors to transport
admissibility and absolute irreducibility to the complexified finite part.
The complex coefficient is irreducible by extension from the algebraic
closure of the coefficient field.

At a Haar measure on the norm-one group, the index tests give a common
coefficient central character, compatible stable class measures and the
two functions. Matsushima's hypothesis gives a finite family \(P_j\) with
the inverse central character and the dual infinitesimal character. Choose
an integer \(z_j=\operatorname{tr}P_j(f_1)\) for each member. The family has
the completeness and inequivalence properties required by pseudo-stabilization.
The stable orbital values and both off-character vanishing clauses allow
pseudo-stabilization to equate \(\sum_j m_jz_j\) with
\(\sum_j m_j\operatorname{ep}(P_j\otimes\xi)/n\), where \(m_j\) is the
corresponding automorphic multiplicity.

The finite-sum calculation casts the alternating sum from \(\mathbb Z\) to
\(\mathbb C\), uses Matsushima's degree-by-degree formula and exchanges the
degree and family sums. Multiplying the trace equality by the nonzero
integer \(n\) and using injectivity of the integer cast gives the desired
identity in \(\mathbb Z\), with witness \(\sum_j m_jz_j\).

## Source

R. Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), 653–665. Matsushima's formula is on
printed p. 655 and the weighted integer trace sum is on p. 657. Lemma 3.2,
printed p. 659, supplies the normalized Euler–Poincaré trace. The comparison
of automorphic traces follows Lemma 4.2, printed pp. 660–661.
Source ID `kottwitz-1992-lambda-adic-simple-shimura`.
File `Kottwitz--On the lambda-adic representations associated to some simple Shimura varieties--1992.pdf`.
SHA256 `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
