# Comparison of Jacquet functionals on one section

`Langlands.Endoscopy.GenericIntertwining.JacquetComparisonStatement` compares
two Jacquet functionals at parameter zero. They are continued along different
lines of inducing representations, which meet at zero up to an equivalence.
Agreement on a single section with a nonzero value is enough.

## Setting

The objects are those of `Langlands.Endoscopy.GenericIntertwining.Jacquet`.
$G$ is a locally compact non-archimedean group with a measurable structure,
$D$ a `Parabolic` with Levi $M$, and $c$ a `JacquetCell` for a subgroup $U$
with character $\chi$. For a line $z\mapsto\pi_z$ of representations of $M$, a
linear functional $\omega$ on the carrier and a subgroup $K$, the predicate
`c.Continues χ D K π ω Ω S A` says the following about the family
$\Omega_z\in W(I_P(\pi_z))$ of $(U,\chi)$-functionals:

- on the open set $A$ it is given by the absolutely convergent Jacquet
  integral
  $\Omega_z f=\int\omega(f(\tilde w_0^{-1}n))\chi(n)^{-1}\,dn$;
- on the connected open set $S\supseteq A$ containing $0$ it is analytic on
  $K$-flat families of sections, which have restrictions to $K$ independent
  of $z$;
- $K$ is compact open with $G=PK$, and every section of $I_P(\pi_0)$ lifts
  to a $K$-flat family.

## Statement

Let $\pi_z$ and $\pi'_z$ be lines of representations of $M$ on carriers $V$
and $V'$. Let $\Omega$ continue for $\omega$ on $(S,A)$ with respect to $K$,
and $\Omega'$ for $\omega'$ on $(S',A')$ with respect to $K'$. Let
$e:\pi'_0\to\pi_0$ be an equivalence of representations of $M$, and
$I(e):I_P(\pi'_0)\to I_P(\pi_0)$ pointwise application of $e$
(`Parabolic.map`). Assume:

- the $(U,\chi)$-functionals on $I_P(\pi'_0)$ form a space of dimension one;
- $f_z$ is a $K$-flat family of sections of $I_P(\pi_z)$ and $f'_z$ a
  $K'$-flat family of sections of $I_P(\pi'_z)$, with $f_0=I(e)f'_0$;
- $b$ is analytic on $S$, $b'$ is analytic on $S'$, the Jacquet integral of
  $f_z$ for $\omega$ converges absolutely to $b(z)$ for $z\in A$, and that of
  $f'_z$ for $\omega'$ converges absolutely to $b'(z)$ for $z\in A'$;
- $b(0)=b'(0)\neq0$.

Then

$$\Omega_0\circ I(e)=\Omega'_0 .$$

The hypotheses do not include $\omega\circ e=\omega'$, and they place no
relation between the two lines away from zero.

## Origin

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3
(`agikms-2410-13504-v3-pdf`), §1.8 p. 27, define $\Omega(\pi_\lambda)$ from a
Whittaker functional $\omega$ on $\pi$ by the Jacquet integral and its
holomorphic continuation. They define $\Omega(w\pi)$ in the same way, by
regarding $\omega$ as a Whittaker functional on $w\pi$. Theorem 1.8.1(1)
relates $\Omega(\pi)$ and $\Omega(w\pi)$ through $R_P(w,\pi)$. §D.2 assumes
that the extended operator acts by one on the generic constituent of
$I_P(\pi)$, and says that for classical groups this follows from
Theorem 1.8.1(1).

That deduction compares $\Omega(\pi)\circ I(\tilde\pi(w))$ with
$\Omega(w\pi)$, where $\tilde\pi(w):w\pi\to\pi$ is the extension. The two
functionals are continued along the lines $\pi_\lambda$ and
$(w\pi)_\lambda$, which need not correspond under $\tilde\pi(w)$ away from
$\lambda=0$, because $w$ moves unramified twists. This statement makes the
comparison at zero with one test section in $I_P(w\pi)$. Here $\pi'$ is the
line through $w\pi$, $\pi$ the line through $\pi$, and $e=\tilde\pi(w)$. A
suitable section is
supported, modulo $P$, in a small neighbourhood inside the open Bruhat cell.
Its Jacquet integrals are then elementary along both lines and take the same
nonzero value at zero when $\omega\circ\tilde\pi(w)=\omega$. The construction
of that section is not part of this statement.

The statement is derived. One-dimensionality is the uniqueness of Whittaker
functionals on induced representations of generic representations, by
Rodier's heredity.
