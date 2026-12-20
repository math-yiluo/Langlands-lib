# Normalized Weyl operators in a common outer Levi

`GenericIntertwining.NormalizedStepStatement` is the descent of normalized
intertwining operators through induction in stages when the Weyl
representative lies in the Levi of a common outer parabolic. This is the
case used in Kaletha–Mínguez–Shin–White, *Endoscopic classification of
representations: inner forms of unitary groups* (arXiv:1409.3731), §2.7,
Lemma 2.7.2 (TeX label `lem:lirdesc2`). There the Weyl element is trivial in
$W(M,G)$, so the outer operators $R_{w^{-1}P|P}^G$ and $l_P^G$ are the
identity. The two auxiliary lemmas in its proof (TeX labels `lem:l1`,
`lem:l2`) then give

$$
R^G_{w^{-1}P_0|P_0}(\psi_0)=\mathcal I_P^G\bigl(R^M_{w^{-1}Q|Q}(\psi_0)\bigr).
$$

Here $P_0\subset P$ and $Q=P_0\cap M$. AGIKMS, *Local intertwining relations
and co-tempered A-packets of classical groups* (arXiv:2410.13504v3), uses this
in the proof of Lemma 6.2.1, pp. 104–105, for permutations of GL blocks and
for reflections of inner blocks. The integral and its normalization are those
of AGIKMS §1.7.

## Setting

`OuterParabolic Q L U` is the outer parabolic $Q=LU$. The source and target
refinements `S` and `T` are parabolics $P=MN$ and $P'=M'N'$ inside $Q$ with
$M,M'\le L$, and `w : L` is the representative. `S.direct` is normalized
induction to $G$, and `S.inside` is normalized induction from $P\cap L$ to
$L$. `Refinement.induce J` applies an operator between inner inductions
pointwise in the normalized iterated model `Refinement.expand`, which is
induction in stages.

The inducing data form a line: representations $\pi_z$ of $M$ on one
carrier $V$, smooth for every $z$ (`Refinement.family`). The target uses the
pullback along the given continuous isomorphism $e:M'\to M$.

## The hypotheses

`StageLine` packages one line of normalized operators $R_z$ (ambient) and
$J_z$ (inner) with a single scalar $r$.

- `ambient`: on a punctured neighbourhood of a point $s$, for every
  section $f$ and every $x\in G$,
  $$
  r(z)\,(R_zf)(x)=\int_{(wNw^{-1}\cap N')\backslash N'} f(w^{-1}nx)\,d\mu(n)
  $$
  in the weak sense of `HasWeylIntegral`, with absolute convergence on all
  smooth dual tests.
- `inner`: the same formula for $J_z$ at the identity of $L$, on the inner
  quotient with measure $\nu$, with the **same** scalar $r(z)$.
- `regular`: every section at $0$ extends to a family $f_z$ with $f_0=f$
  such that, for each $x$ and each linear functional $\ell$ on $V$, both
  $z\mapsto\ell((R_zf_z)(x))$ and $z\mapsto\ell((J_z\,\mathrm{slice}_x f_z)(1))$
  are meromorphic on $\Omega$ and continuous at $0$.

The statement adds the remaining hypotheses:

- $\Omega$ is preconnected and contains $s$ and $0$;
- $r$ is nonzero on a punctured neighbourhood of $s$;
- the inner measure $\nu$ is the pushforward of $\mu$ along
  `Refinement.weylQuotientEquiv`;
- $w$ lies in a compact subgroup of $L$;
- $M$ is closed;
- $N'$ is a limit of compact subgroups;
- $G$ is second countable.

The conclusion is $R_0=\mathrm{induce}(J_0)$.

## Where the hypotheses come from

The equal scalar is the content of `lem:l1` and `lem:l2` in this case. The
moving roots of $w$ all lie in $L$. So the factor $r$ of AGIKMS §1.7 and its
$\lambda$-constant, a product over the sets $\Delta_1(w)$ and $\Delta_2(w)$ of
inverted roots, agree whether computed in $G$ or in $L$. The outer factors are
$1$. The measure condition is the choice of the same
measures on the moving root spaces in both integrals.

The `regular` field covers holomorphy of the normalized operators at $0$.
For its parameters AGIKMS §1.7 recalls it from Arthur, Proposition 2.3.1,
and Mok, Proposition 3.3.1. KMSW argue for parameters in general position and
then continue analytically. Here regularity is a hypothesis on the given
families, not a consequence.

## Source scope

KMSW prove these lemmas for unitary groups and their inner forms, for a
quadratic field extension $E/F$. AGIKMS applies the same argument to its
quasi-split classical groups. The statement assumes only the parabolic data,
and the group-specific input is in the hypotheses above.

## Proof outline

On the punctured neighbourhood of $s$,
`Refinement.eq_induce_of_hasWeylIntegral` applies to $r(z)R_z$ and
$r(z)J_z$. Since $r(z)\neq 0$, it gives $R_z=\mathrm{induce}(J_z)$. By
`Refinement.induce_eval` the two coefficient functions agree there. The
identity theorem for meromorphic functions on the preconnected set $\Omega$,
together with continuity at $0$, gives equality of coefficients at $0$.
Linear functionals separate vectors, so $R_0$ and $\mathrm{induce}(J_0)$
agree at every point.

This file contains the statement only.
