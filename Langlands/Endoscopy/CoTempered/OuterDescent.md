# Restriction of the final reflection to an intermediate summand

`MainDiagram.OuterDescentStatement` is the case of the final reflection
$u_t$ in the proof of Lemma 6.2.1 of AGIKMS, *Local intertwining relations
and co-tempered A-packets of classical groups* (pp. 104–105). There the
paired normalized operator of $u_t$ on $I_P(\pi_M)$, restricted to
$I_{P'}(\pi_{M'})$, is the paired normalized operator for the maximal
parabolic $P'$. The source cites Kaletha–Minguez–Shin–White,
*Endoscopic classification of representations: inner forms of unitary
groups*, Lemma 2.7.2. Here $P'$ has Levi $M'=\mathrm{GL}\times G'$, and
$\pi_{M'}$ is the GL block tensored with a summand of the induction of
the remaining blocks to $G'$. The statement records the analytic part of
this restriction, from convergent integrals to the operators at zero.

The setting is the one of `RawContinuationStatement` in
`RawContinuation`. A `Reflection` of an `OuterParabolic` $P=MN$ consists
of a refinement with Levi $M_0\subseteq M$ and radical $N_0$, and one
Weyl representative $w$ normalizing $M$ and $M_0$. It keeps
$M\cap N_0$ positive and moves all of $N$ to the opposite side. The group $G$ is a locally
compact, Hausdorff, second countable nonarchimedean group, and the fine
Levi is closed. In the source, $P=MN$ is the maximal parabolic $P'$
and the refinement is the parabolic $P$ of $\pi_M$. A Haar measure
$\mu$ on $N$ pushes forward to the measure $\nu$ on the maximal Weyl
quotient. Through representatives $u_0(n)$ with $u_0(n)n^{-1}\in M\cap N_0$
it pushes forward to the measure $\nu_0$ on the refined Weyl quotient.

A family of fibers $F_s$ ($s\in\mathbb C$) carries, at each $s$, the
maximal induction $I_s$ and its translate $I'_s$, the finer inductions
$P_{0,s}$, $P'_{0,s}$, the inclusions $i_s:I_s\to P_{0,s}$ and
$i'_s:I'_s\to P'_{0,s}$, and the maximal operator $M_s:I_s\to I'_s$.
A further family $B_s:P_{0,s}\to P'_{0,s}$ is given, together with charts
identifying the spaces at $s$ with those at $0$. Raw operators $J_s$ and
$J_{0,s}$ are also given. The hypotheses are:

- on a punctured neighborhood of some point, `Convergent` realizes $J_s$
  and $J_{0,s}$ by the two Weyl integrals for the same representative $w$,
  in models where $i_s$ and $i'_s$ come from one inducing embedding as in
  `Reflection.Inclusions`;
- `RawRegular`: in the charts, every algebraic dual coefficient of
  $J_{0,s}i_s$ and $i'_sJ_s$ is meromorphic on the plane, and all are
  continuous on one common punctured neighborhood of zero;
- one common normalizer $c$ near zero off the origin:
  $M_s=c(s)J_s$ and $B_s=c(s)J_{0,s}$;
- regularity at zero: in the charts, every algebraic dual coefficient of
  $B_si_s$ and of $i'_sM_s$ is continuous at $s=0$.

In the source one normalizing factor serves both operators. Since
$M\cap N_0$ stays positive, the roots of $N_0$ made negative by $w$ are
exactly those of $N$; compare the decomposition of these roots in the
proof of the lemma `lem:l1` of KMSW, §2.7 (chap2.tex). Regularity at
zero is the holomorphy at zero of the normalized operators, by which the
source defines them at the origin.

The conclusion has two parts. First, $B_0\,i_0=i'_0\,M_0$ on $I_0$.
Second, take maps $e_D:P'_{0,0}\to P_{0,0}$ and $e_O:I'_0\to I_0$, for
instance the induced extensions composed with the pairings. If they are
compatible with the inclusions, $e_D\,i'_0=i_0\,e_O$, then
$e_DB_0\,i_0=i_0\,e_OM_0$. This is the restriction identity of the
source for the paired operators, with $i_0$ the inclusion of
$I_{P'}(\pi_{M'})$. The compatibility of the extensions is an input of
the statement.
