# Detecting the incident index

`Langlands.Endoscopy.Tempered.incidentChoice` proves `IncidentChoiceStatement`.
It extracts coefficients from an assumed criterion for regular slices.
The motivating comparison of regular nilpotent terms occurs in
[AGIKMS, Appendix D.4](https://arxiv.org/abs/2410.13504v3), pp. 188–189.

Write $t=s^2$. An index $j$ is incident at $r$ if $x_r$ lies in the
closure of the set of $t^n\cdot(g^{-1}\cdot X_j)$ for $n\geq 0$ and
$g\in G$. The hypothesis gives `RegularSlices` for every pair $w,\Delta$
satisfying $w_j=\Delta_r u_j$ on incident pairs.

Suppose some $r$ has no incident index. Take all row weights zero and
$\Delta$ the characteristic function of $r$. The incident equations hold,
so a regular slice exists at $r$. Its weight equation forces its volume
coefficient to be zero, contradicting the nonzero measured germ value.
This proves existence.

Now take the reference weights $u$ and constant coefficient one. The
resulting slice at $r$ gives an index $j$ and a compact open set $U$.
The orbital integral of $1_U$ at $x_r$ is nonzero. Thus some
$g^{-1}\cdot x_r$ belongs to $U$, since otherwise the integrand would
vanish everywhere on the quotient. Every incident index must reach $U$
at arbitrarily large dilation exponents. Indeed, choose $b$ with
$t\cdot(b\cdot x_r)=x_r$. Commutation of the actions shows by induction
that $t^m\cdot(b^m\cdot x_r)=x_r$. For any threshold $m$, the continuous map
$$
y\longmapsto t^m\cdot((g^{-1}b^m)\cdot y)
$$
takes $x_r$ into $U$. Its inverse image of $U$ is an open neighborhood of
$x_r$, hence contains a dilated conjugate from the incident index. Its
image has exponent at least $m$.

The slice eventually excludes every index except $j$, proving uniqueness.
The reference weight $u_j$ equals the slice coefficient and is nonzero by
the volume identity. For arbitrary weights $w$, division by $u_j$ solves
the incident equation at each regular term. Writing $J(r)$ for the unique
index, the criterion now gives regular slices with
$\Delta_r=w_{J(r)}/u_{J(r)}$. This equals one whenever the two weights
agree at an incident index. Uniqueness is for a fixed $r$ and does not
require injectivity of $J$.
