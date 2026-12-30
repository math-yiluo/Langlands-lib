# A uniform change of Fourier phase on a small ball

Write $B$ for the kernel pairing and use the maximum norm in finite Lie
coordinates. The purpose of `OrbitPhase.phase_shift` is to exhibit a single
conjugation changing the Fourier phase by a fixed nontrivial character value
throughout a ball. It combines the elementary duality estimate below with the
local exponential from `AmbientExponentialProof`.

Fix a compact set $L$ of possible centers. Choose $a$ with $\psi(a)\ne1$ and
$R>0$ such that $\psi$ is trivial on the open ball of radius $R$ at zero.
`pairing_bounds` uses the isomorphism to the dual induced by $B$. For any
nonzero $b$, choose an index $i$ of maximal coordinate norm. If $p_i$ pairs
with a vector to give its $i$th coordinate, then $u=(a/b_i)p_i$ satisfies
$B(u,b)=a$ and $\|u\|\|b\|$ has a fixed upper bound. The operator norm of
the coordinate form also bounds $|B(x,y)|$ by a constant times
$\|x\|\|y\|$.

`small_step` supplies a constant $D\ge1$ such that for $\|u\|<1/D$ there is
a rational point $g$ acting isometrically and satisfying

$$
 \|g\cdot v-v\|\le D\|u\|\|v\|,\qquad
 \|g\cdot v-v-[u,v]\|\le D\|u\|^2\|v\|.
$$

The adjoint matrix of the rational exponential is the exponential of the
adjoint differential. On a sufficiently small ball the norm of its difference
from the identity equals the norm of the differential and is strictly below
one. The exponential tail after the linear term is bounded quadratically by
`LocalExp.exp_tail_bound`. The ultrametric inequality bounds the action of a
matrix on a vector by the product of their maximum norms. In particular the
displacement of a nonzero vector has strictly smaller norm than the vector,
which proves isometry.

Take $M\ge1$ dominating $D$, both pairing constants and the norms on $L$.
Put $\varepsilon=\min(1,R/(8M^3))$ and $A=\max(2,2M^3/\varepsilon)$.
Suppose $0<r\le1$, $z\in L$ is regular, and $w$ satisfies

$$
 r\|w\|\le1+\|[z,w]\|,\qquad r^2\|w\|>A.
$$

Then $b=[z,w]\ne0$. For the vector $u$ chosen by duality for $b$,
$\|u\|r\|w\|\le2M$ and $\|u\|M^2<\varepsilon r$. Thus `small_step`
applies and $g$ moves $z$ by at most $\varepsilon r$. Invariance of the
pairing in its infinitesimal form gives $B([u,z],w)=B(u,[z,w])=a$.
For $\|v-z\|\le\varepsilon r$ split the error as

$$
 g\cdot v-v-[u,z]=(g\cdot z-z-[u,z])+(g\cdot(v-z)-(v-z)).
$$

The quadratic and linear bounds, respectively, show that after pairing with
$w$ this error has norm at most $4M^3\varepsilon<R$. The numerical
inequalities are collected in `step_bounds`. The character of the actual
phase difference is therefore $\psi(a)$ throughout the ball.
