# Convergence on a filtered matrix orbit

`Langlands.Endoscopy.Tempered.FilteredConvergenceStatement` is a criterion for convergence of orbital integrals. It combines local exponential coordinates with an integration argument for nilpotent terms motivated by [AGIKMS, Appendix D.4](https://arxiv.org/abs/2410.13504v3).

Let $F$ be a nonarchimedean local field of characteristic zero. Work with matrices on a finite coordinate space over $F$, with field and index type in universe zero. Let $G$ be a locally compact second countable subgroup of the matrix units acting by conjugation on a linear subspace $L$ of matrices. Assume there is an open partial homeomorphism from $L$ to $G$ around zero taking zero to one and given by the matrix exponential on its source.

Given integer-indexed subspaces $W_i$ of the coordinate space, put $U_a=\sum_{i\ge a}W_i$ and let $R_k$ consist of $z\in L$ satisfying $zU_a\subseteq U_{a+k}$ for all $a$. Assume the subgroup $P$ described by $gU_a\subseteq U_a$ for all $a$ has compact left quotient. Let $x\in R_2$ and suppose

* every $z\in R_2$ equals $[x,y]$ for some $y\in R_0$,
* `HasConjugationDensity` holds on $(R_{-1},R_0,R_2)$ at $x$. This requires a continuous nonnegative weight $w$ on $R_2$, positive at $x$, satisfying
  $$
  |\det S|_F w(z)=|\det T|_F w(Tz)
  $$
  for simultaneous conjugation by any matrix unit inducing automorphisms on all three steps, with $S$ and $T$ the automorphisms on $R_0$ and $R_2$. Absolute values here are Haar scaling factors.

For any two-sided Haar measures on $G$ and $H=G_x$ and compatible measure $\nu$ on $H\backslash G$, the orbit function of every Schwartz–Bruhat test on $L$ is integrable against $\nu$, and a distribution on $L$ realizes the orbital integral on all tests. The measurable structures are Borel, with measurable multiplication on $H$.
