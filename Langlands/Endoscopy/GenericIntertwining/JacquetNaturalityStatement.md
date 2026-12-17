# Naturality of the Jacquet functional

`Langlands.Endoscopy.GenericIntertwining.JacquetNaturalityStatement` compares
Jacquet functionals for two Levi Whittaker functionals related by an
equivalence of inducing representations.

## Setting

The objects are those of `Langlands.Endoscopy.GenericIntertwining.Jacquet`.
$G$ is a locally compact non-archimedean group with a measurable structure,
$D$ a `Parabolic` with Levi $M$, $c$ a `JacquetCell` for a subgroup $U$ with
character $\chi$, and $K$ a subgroup. For a line $z\mapsto\pi_z$ of
representations of $M$ and a linear functional $\omega$ on the carrier, the
predicate `c.Continues χ D K π ω Ω S A` says the following about the family
$\Omega_z\in W(I_P(\pi_z))$ of $(U,\chi)$-functionals:

- on the open set $A$ it is given by the absolutely convergent Jacquet
  integral
  $\Omega_z f=\int\omega(f(\tilde w_0^{-1}n))\chi(n)^{-1}\,dn$;
- on the connected open set $S\supseteq A$ containing $0$ it is analytic on
  $K$-flat families of sections;
- $K$ is compact open with $G=PK$, and every section of $I_P(\pi_0)$ lifts
  to a $K$-flat family.

## Statement

Let $\pi_z$ and $\pi'_z$ be lines of representations of $M$ on carriers $V$
and $V'$, with continuation families $\Omega$ for $\omega$ on $(S,A)$ and
$\Omega'$ for $\omega'$ on $(S',A')$, where $S\subseteq S'$ and
$A\subseteq A'$. Let $e_z:\pi'_z\to\pi_z$ be equivalences of representations of
$M$ with one underlying linear map, $e_z=e_0$, and assume $\omega\circ e_0=\omega'$.
Let $I(e_0):I_P(\pi'_0)\to I_P(\pi_0)$ be pointwise application of $e_0$
(`Parabolic.map`). Then

$$\Omega_0\circ I(e_0)=\Omega'_0 .$$

## Origin

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3
(`agikms-2410-13504-v3-pdf`), §1.8 p. 27, define $\Omega(\pi_\lambda)$ from
a Whittaker functional $\omega$ on $\pi$ by the Jacquet integral and its
holomorphic continuation. They also define $\Omega(w\pi_\lambda)$ by regarding
$\omega$ as a Whittaker functional on $w\pi$. In §1.10 and §D.2, an extension
$\tilde\pi(w)$ turns $R_P(w,\pi)$ into an endomorphism of $I_P(\pi)$. When
$\tilde\pi(w)$ preserves $\omega$, this statement with $\pi'=w\pi$ and
$e=\tilde\pi(w)$ gives $\Omega(\pi)\circ I(\tilde\pi(w))=\Omega(w\pi)$.
Composed with Theorem 1.8.1(1), this shows that the extended operator
preserves $\Omega(\pi)$. The statement is derived. It is the naturality of
the Jacquet integral in $\omega$, transported to the continued functional by
uniqueness of analytic continuation.
