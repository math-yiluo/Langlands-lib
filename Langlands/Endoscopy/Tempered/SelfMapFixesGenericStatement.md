# The paired operator fixes the generic summand of normalized induction

`Langlands.Endoscopy.Tempered.SelfMapFixesGenericStatement` gives the
hypothesis `Langlands.Endoscopy.Tempered.FixesGeneric` for the operators of
§D.2, built on normalized parabolic induction. It takes two inputs at each
inducing representation: Theorem 1.8.1(1) and the compatibility of the
paired extension with the Jacquet functional.

## Setting

$G$ is a locally compact non-archimedean group and $P$ a `Parabolic` of $G$
with Levi $M$. $w$ is a `Lift P P`, a representative normalizing $M$; for a
representation $\pi$ of $M$, $w\pi$ (`w.act π`) is $\pi$ on the same space
with $m$ acting by $\pi(w^{-1}mw)$. For a family $(\pi_b)_{b\in J}$ of
representations of $M$ take:

- operators $R_b:I_P(\pi_b)\to I_P(w\pi_b)$ (`P.ind`), the normalized
  intertwining operators $R_P(w,\pi_b)$ in the application;
- equivalences $A_b:w\pi_b\to\pi_b$, the extension paired with $u$, so that
  $\tilde\pi_b(w)=A_b$ up to the pairing scalar;
- the extended operators $T_b=I(A_b)\circ R_b$ (`Lift.selfMap`), where
  $I(A_b)$ is `P.map (A b)`, pointwise application of $A_b$;
- irreducible `Splitting`s $D_b$ of $I_P(\pi_b)$.

Write $W(V)$ for the $(U,\chi)$-functionals on $V$.

## Statement

Assume, for every $b$ with $W(I_P(\pi_b))\ne0$:

1. $\dim W(I_P(\pi_b))=1$;
2. there are $\Omega_b\in W(I_P(\pi_b))$, nonzero, and
   $\Omega^w_b\in W(I_P(w\pi_b))$ with
   $$\Omega^w_b\circ R_b=\Omega_b,\qquad \Omega_b\circ I(A_b)=\Omega^w_b.$$

Then `FixesGeneric` holds for the operators $T_b$: they fix every generic
summand of every $D_b$.

## Origin

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3
(`agikms-2410-13504-v3-pdf`), §D.2 pp. 181–182, assume that
$\langle u,\tilde\pi_{M,\mathfrak w}\rangle R_P(w_u,\tilde\pi_{M,\mathfrak w},\phi_M)$
acts by $1$ on the generic constituent $\pi_{\mathfrak w}$. For classical
groups they derive this from Theorem 1.8.1(1) (§1.8 p. 27) and Lemma 6.3.1.

In the hypotheses, $\Omega_b=\Omega(\pi_b)$ and $\Omega^w_b=\Omega(w\pi_b)$
are the Jacquet functionals defined by a Levi Whittaker functional
$\omega$ and by the same $\omega$ regarded on $w\pi_b$. The first equation
is the nonexceptional case of Theorem 1.8.1(1). The second holds when
$\omega\circ A_b=\omega$; see
`Langlands.Endoscopy.GenericIntertwining.JacquetNaturalityStatement`. Both
are hypotheses here; the statement does not derive either one. For
$G=\mathrm O_{2n}$, Remark D.2.2 replaces $G$ by $G^\circ=\mathrm{SO}_{2n}$
with $u$ taken for $G^\circ$. Then $\det w_u=1$, so the exceptional case of
Theorem 1.8.1(1), with $L(\epsilon)$, does not enter.

When dimension one holds at one $b_0$ and $W(I_P(\pi_b))=0$ for $b\ne b_0$,
as in `Langlands.Endoscopy.Tempered.GenericCoefficientStatement`,
hypothesis 1 holds.
