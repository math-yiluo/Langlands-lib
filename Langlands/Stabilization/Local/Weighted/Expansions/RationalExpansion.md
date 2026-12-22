# Orbital expansion with rational roots and a specified set of active roots

`RationalExpansionStatement` is the analytic implication for the expansion
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.3.3(ii), p. 283 and II.3.4, pp. 284–285. It uses the inversion
of II.3.2(3), p. 281. Measures are fixed throughout. The orbital application
uses a basis $B_i$ of normalized orbital distributions at the semisimple
class filter $p$ and ordinary restrictions $r_L$. Write $[\gamma]_L$ for
the image modulo the kernel of induction defined by $r_L$.

The input root system $R$ in a Euclidean space specifies the chambers and
Levi spaces. Each nonzero root $\alpha$ restricted to $a$ has numerator
$\chi(\alpha)\in S\subseteq\mathbb Z^I$ and a common denominator $N>0$.
The real coordinate map $X$ on numerators incorporates division by $N$,
so $X(\chi(\alpha))=\alpha$. In the correction family $c_i(t)$ the
character is evaluated at $\chi(\alpha)/N$ and the vector is
$q_i(\alpha)\alpha$. The absolute value is residue normalized. Outside
`active` the vectors vanish. One can take `active` to be $S$ for a full
system. To allow fewer roots as in II.3.4 one can use a subset carrying
all the nonzero vectors. The statement assumes such root and vector data.

Suppose the linear families $f_K$ of shifted values and the quotient
functionals $w_L$ satisfy the corrected estimates on each basis element,
$$
w_L([B_i]_L)\sim\sum_{K\in\mathcal L(L)}
  (\operatorname{Ind}_a^L c_i(t))_L^K(0)\, f_K(B_i)(t).
$$
Each family operation in a summand takes place in the roots $R_K$ vanishing
on $K$. The relation is `Equivalent S d` for the given radius and the
full set of numerator wall conditions, including inactive directions.

Then for each $\gamma$ there exists $g\sim f_a(\gamma)$ whose local
almost everywhere germ is
$$
\sum_{L\in\mathcal L(a)} \sum_{J\in\mathcal J_L}
  (1\otimes w_L)\big((-1)^{n_L}\,\operatorname{rationalRhoJ}^L_J(\gamma)\big).
$$
Here $n_L=\dim a-\dim L$ and $\mathcal J_L$ uses the active numerators
of the nonzero restrictions of $R_L$ and this prescribed rank. When no
such basis exists the sum for $L$ is empty. `rationalRhoJ` uses the signed
Euclidean covolume divided by $2^{n_L}$ to sum over both signs. The formula
keeps the inversion sign in II.3.2(3) explicit, separate from the signed
volume in II.3.2(5) and II.3.4(1). Establishing the inputs for specific
weighted integrals and identifying the groups of II.3.3(i) are separate
questions.
