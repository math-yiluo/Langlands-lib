# The truncated Théorème 1.3 from (LD)

`Langlands.Henniart.weilTruncatedConductorCount.{uK, uW}` proves
`Langlands.Henniart.WeilTruncatedConductorCountStatement.{uK, uW}`: assuming
(LD) (`LaumonDeligneCountStatement.{uK, uW}`), for every prime \(p\), every
p-adic field \(K\) and all \(k,j\) with \(j<(k+1)\,e_K\),
\[
C_K(k+1,j)=(q_K-1)\,q_K^{\,j}\quad\text{in } ℕ∞ .
\]
The field universe `uK` and the representation universe `uW` are independent.
[Statement and notation](HenniartWeilElementaryLayer.md)

This is the truncated form of Henniart (1988), Proposition 4.3 and
Théorème 4.4
([p. 511](https://www.numdam.org/article/ASENS_1988_4_21_4_497_0.pdf#page=16),
source `henniart-1988-numerical`), as used in the proof of Proposition
`prop:LDcount`(c) of the numerical LLC route note
(`operator-numerical-llc-route-2026-11-16`, `numerical-LLC-route.tex`, lines
804–817 and 842–846). Henniart proves the untruncated statement for fields of
characteristic \(p\). The proof here works over p-adic fields and uses (LD)
only at Swan exponents \(1\le s<d\,e_K\).

Throughout, \(C_K(n,j)\) is `Numerical.weilConductorCount K (n - 1) j` and
\(T_K(d,s)\) is `Numerical.weilTwistIrreducibleCount K (d - 1) s`. The module
proves three helper lemmas in namespace
`Langlands.Henniart.TruncatedConductorCount` and then the main theorem. It
introduces no definitions.

## The base value \(C_K(n,0)=q_K-1\)

`weilConductorCount_zero K k` proves
\(C_K(k+1,0)=q_K-1\) for every rank \(k+1\). This is Henniart (1988), §3.2
([p. 508](https://www.numdam.org/article/ASENS_1988_4_21_4_497_0.pdf#page=13)).
Henniart argues that a representation of Swan conductor zero is tame, hence
induced from an unramified extension, so it is irreducible on inertia only in
dimension one. The Lean proof goes through types of inertia instead.

Take \(\varphi\) = `Weil.Local.localGeometricFrobenius K`, of degree one
(`localDegreeInt_localGeometricFrobenius`). By `TameTypes.weilConductorCount_eq`,
\(C_K(k+1,0)\) is the number of type classes fixed by conjugation by
\(\varphi\) whose rank divides \(k+1\) and whose break \(b\) satisfies
\((k+1)\,b\le 0\). The last condition says \(b\le 0\). The lemma
`finrank_eq_one_of_inertiaBreak_nonpos` shows that such a fixed type has rank
one. A fixed type is trivial on some upper group of nonnegative index
(`TameTypes.exists_nat_of_fixed`). So, by `TameOrbit.inertiaBreak_le_iff`, a
break \(b\le 0\) makes it trivial on every positive upper group. Its kernel is
open, hence closed, so it contains wild inertia
(`TameOrbit.wildIn_le_of_isClosed`). A wild constituent is therefore trivial and
equals `TameOrbit.trivObj` up to equivalence (`TameOrbit.wildClass_eq_triv`).
Then the type lies over the trivial class, and `TameOrbit.over_trivObj_iff`
gives rank one. This repeats the converse direction of the proof of
`TameOrbit.over_trivObj_iff`.

Hence the set of fixed type classes counted for \(C_K(k+1,0)\) is the set
counted for \(C_K(1,0)\). Unfolding \(C_K(1,0)\) leaves the single term
\(T_K(1,0)\), which is \(q_K-1\) by `weilRankOneCount`.

## The difference identity

`weilConductorCount_succ K k j` proves, for \(N=k+1\),
\[
C_K(N,j+1)=C_K(N,j)+\sum_{m\mid N,\ m\mid j+1}T_K\big(N/m,\,(j+1)/m\big)
\quad\text{in } ℕ∞ .
\]
This is the route note's identity for \(C_L(n,j)-C_L(n,j-1)\), written as a
sum so that no subtraction in `ℕ∞` occurs. For a divisor \(d\) of \(N=dm\), the
inner range of \(C_K(N,\cdot)\) ends at \(dj/N=j/m\). Passing from \(j\) to
\(j+1\) adds the term \(s=(j+1)/m\) exactly when \(m\mid j+1\)
(`Nat.succ_div`). Reindexing the divisors by \(d\mapsto N/d\)
(`Nat.sum_div_divisors`) puts the added terms in the stated form.

## The comparison under (LD)

`sum_eq_of_laumonDeligne K hLD k t` proves that for \(1\le t<(k+1)\,e_K\) the
sum above in rank \(N=k+1\) at \(t\) equals the same sum in rank \(N+t\):
\[
\sum_{m\mid N,\ m\mid t}T_K(N/m,\,t/m)=\sum_{m\mid N+t,\ m\mid t}T_K\big((N+t)/m,\,t/m\big).
\]
When \(m\mid t\), \(m\) divides \(N\) exactly when it divides \(N+t\), so both
sums run over the same set. Write \(N=mb\) and \(t=ma\). Then \(1\le a\), and
\(a<b\,e_K\) follows from \(t<N e_K\). So (LD) applies to the pair
\((b,a)\) and gives \(T_K(b,a)=T_K(b+a,a)\), and \(b+a=(N+t)/m\).

## The main induction

The theorem first proves, by strong induction on \(r\), that for every p-adic
field \(L\) (in the same universe `uK`) and every \(j<p^r e_L\),
\(C_L(p^r,j)=(q_L-1)\,q_L^{\,j}\). For fixed \(r\) and \(L\) it inducts on \(j\).

- \(j=0\): `weilConductorCount_zero`.
- Step \(j\to j+1\) with \(p^r\mid j+1\): write \(j+1=p^r l\) with \(l\ge1\).
  `weilConductorCountStep` (Henniart's Corollaire 1.4) gives
  \(C_L(p^r,p^r l)=q_L\,C_L(p^r,j)\), and the induction hypothesis on \(j\)
  finishes the step.
- Step \(j\to j+1\) with \(p^r\nmid j+1\): put \(M=p^r+j+1\) and write
  \(M=p^v m\) with \(p\nmid m\) (`Nat.exists_eq_pow_mul_and_not_dvd`). If
  \(v\ge r\), then \(p^r\mid M\), so \(p^r\mid j+1\), which is excluded. Hence
  \(v<r\). `weilTameReduction` at \((v,m)\), with the strong induction
  hypothesis for every \(r'\le v\) and every field \(L'\), gives
  \(C_L(M,i)=(q_L-1)\,q_L^{\,i}\) for \(i<M e_L\). This applies to \(i=j\) and
  \(i=j+1\), because \(j+1<M\le M e_L\) (as \(e_L\ge1\),
  `ramificationIndex_pos`). With \(D\) the sum of the difference identity in
  rank \(p^r\) at \(j+1\), the difference identity and the (LD) comparison give
  \[
  C_L(p^r,j+1)=C_L(p^r,j)+D=(q_L-1)q_L^{\,j}+D=C_L(M,j)+D=C_L(M,j+1)
  =(q_L-1)\,q_L^{\,j+1}.
  \]
  The (LD) comparison applies since \(1\le j+1<p^r e_L\). Only additions and
  equalities in `ℕ∞` occur.

The case \(r=0\) needs no separate treatment, since \(p^0\) divides every
\(j+1\). Finally, for a general rank write \(k+1=p^r m\) with \(p\nmid m\).
`weilTameReduction` at \((r,m)\), with the result above for every \(r'\le r\),
gives \(C_K(k+1,j)=(q_K-1)\,q_K^{\,j}\) for \(j<(k+1)\,e_K\).
