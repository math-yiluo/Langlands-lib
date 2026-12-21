# Lifting central translates of Levi tests by compact averaging

`Langlands.Jacquet.DeepTranslateStatement` is a test function version of
the trace step suggested by B. Xu, *On the cuspidal support of discrete series
for p-adic quasisplit Sp(N) and SO(N)*, arXiv:1504.08364, Appendix C, the
application of Casselman's formula to central translates (TeX lines 2711–2740).
Xu compares character values at sufficiently contracting elements.
The explicit averaging construction here is derived from the Library's
`Jacquet.IsIwahoriContraction` and `Hecke.Homomorphism.heckeAction_rightModule`.
The statement concerns traces alone and makes no assertion on matching orbital
integrals.

Let \(G,H\) be locally compact Hausdorff nonarchimedean groups with Borel
Haar measures \(\mu,\nu\). Let \(\iota:H\to G\) be a continuous
homomorphism whose image \(M\) normalizes \(N\leq G\). Fix a central
element \(a\in H\), a test \(f\) on \(H\) and a locally constant
multiplicative character \(\delta:H\to\mathbb C\).
`DeepLevel` chooses a compact open subgroup \(K\) and an opposite subgroup
so that \(\iota(a)\) satisfies `IsIwahoriContraction` for \(K,N,M\)
and this opposite subgroup. On \(\iota^{-1}K\) the character is trivial
and \(f\) is bi-invariant.

Write \(t_n(h)=f(a^{-n}h)\). The test `DeepLevel.lift` is the right
Hecke action of \(\delta t_n\) along \(\iota\) on
\(e_K=1_K/\mu(K)\). Thus its integrated operator is
\(\rho(e_K)(\rho\circ\iota)(\delta t_n)\), with measures
\(\mu\) and \(\nu\) respectively. This fixes the order of the two
factors even when the groups are noncommutative.

Take admissible complex representations \(\rho,\sigma\) of \(G,H\) and
a surjection \(q\) between their spaces with kernel exactly the span of
the \(N\)-coinvariant relations for \(\rho\). Require
\[
  \sigma(h)q(v)=\delta(h)q(\rho(\iota(h))v).
\]
For normalized Jacquet modules \(\delta\) is the inverse half modulus.
Given endomorphisms \(A,B\) satisfying \(qA=Bq\), the conclusion for all
sufficiently large natural numbers \(n\) is
\[
  \operatorname{tr}\bigl(\rho(e_K)(\rho\circ\iota)(\delta t_n)A\bigr)
       =\operatorname{tr}\bigl(\sigma(t_n)B\bigr).
\]
These are finite-rank traces in `BaseChange.twistedDistribution`. Taking
both endomorphisms to be the identity gives the ordinary formula. The
threshold may depend on the representation. This formulation allows a
different choice of coordinates on each group and on the quotient space.
