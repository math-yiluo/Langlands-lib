# Comparison of Jacquet functionals at zero through the open cell

`Langlands.Endoscopy.GenericIntertwining.OpenCellComparisonStatement` compares
two Jacquet functionals at parameter zero. They are continued along different
lines of inducing representations, which meet at zero up to an equivalence
$e$. The functionals at zero correspond under $e$ when the Levi functionals do
and the open cell has the usual geometry.

## Setting

The objects are those of `Langlands.Endoscopy.GenericIntertwining.Jacquet`.
$G$ is a locally compact non-archimedean group with its Borel structure, $D$ a
`Parabolic` with parabolic subgroup $P$ and Levi $M$, and $c$ a `JacquetCell`
for a subgroup $U$ with character $\chi$. The cell has a representative
$\tilde w=$ `c.long` and an integration domain $N_c=$ `c.domain` with a Haar
measure. For a line $z\mapsto\pi_z$ of representations of $M$, a linear
functional $\omega$ on the carrier and a subgroup $K$, the predicate
`c.Continues χ D K π ω Ω S A` says that the family
$\Omega_z\in W(I_P(\pi_z))$ of $(U,\chi)$-functionals is given on the open set
$A$ by the absolutely convergent Jacquet integral
$$\Omega_z f=\int_{N_c}\omega\bigl(f(\tilde w^{-1}n)\bigr)\chi(n)^{-1}\,dn,$$
continues analytically on the connected open set $S\ni 0$ along $K$-flat
families of sections, and that $K$ is compact open with $G=PK$ and every
section at $0$ lifts to a $K$-flat family.

## Statement

Let $\pi_z$ and $\pi'_z$ be lines of representations of $M$ on carriers $V$
and $V'$. Let $\Omega$ continue for $\omega$ on $(S,A)$ with respect to $K$,
and $\Omega'$ for $\omega'$ on $(S',A')$ with respect to $K'$. Let
$e:\pi'_0\to\pi_0$ be an equivalence of representations of $M$, and
$I(e):I_P(\pi'_0)\to I_P(\pi_0)$ pointwise application of $e$
(`Parabolic.map`). Assume:

- the $(U,\chi)$-functionals on $I_P(\pi'_0)$ form a space of dimension one;
- $P$ and $N_c$ are closed in $G$;
- the map $P\times N_c\to G$, $(p,n)\mapsto p\,\tilde w^{-1}n$, is an open
  embedding;
- $\tilde w\in K$ and $\tilde w\in K'$;
- the restriction of $\chi$ to $N_c$ has open kernel;
- the inflation of $\pi'_0$ to $P$ through the projection $P\to M$ is smooth;
- $\omega\circ e=\omega'$ and $\omega'\neq0$.

Then
$$\Omega_0\circ I(e)=\Omega'_0 .$$

No relation between the two lines away from zero is assumed.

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
Theorem 1.8.1(1). That deduction compares $\Omega(\pi)\circ I(\tilde\pi(w))$
with $\Omega(w\pi)$, where $\tilde\pi(w):w\pi\to\pi$ is the extension; here
$\pi'$ is the line through $w\pi$, $\pi$ the line through $\pi$, and
$e=\tilde\pi(w)$. The two lines need not correspond under $e$ away from zero,
because $w$ moves unramified twists.

The statement is derived. For a parabolic subgroup of a reductive $p$-adic
group, with $N_c=\tilde w\bar N\tilde w^{-1}$ for the opposite radical
$\bar N$ and $K$ a special maximal compact subgroup containing $\tilde w$, the
geometric assumptions are the openness of the big cell $P\bar N$ with
$P\times\bar N\to P\bar N$ a homeomorphism. The comparison then uses the
standard test section: for a vector $v'$ with $\omega'(v')\neq0$ and a compact
open subgroup $N_0\subseteq N_c\cap K\cap K'$ on which $\chi$ is trivial, the
section of $I_P(\pi'_0)$ supported on $P\tilde w^{-1}N_0$ with value $v'$ at
$\tilde w^{-1}$ has, along both lines, flat families whose Jacquet integrals
are the constant $\operatorname{vol}(N_0)\,\omega'(v')$. One-dimensionality of
the Whittaker functionals then identifies the two functionals at zero, as in
`Langlands.Endoscopy.GenericIntertwining.JacquetComparisonStatement`. For
induced representations of generic representations, one-dimensionality is
Rodier's heredity.
