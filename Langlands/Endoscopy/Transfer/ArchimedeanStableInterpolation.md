# Finite interpolation of archimedean stable orbital integrals

`Langlands.Endoscopy.Transfer.Archimedean.StableInterpolationStatement`
assumes `CentralAverageStatement`. Work with the auxiliary extension
$C\to J\overset{\pi}{\to}H$, the real Lie group structure on $J(F)$
and coherent stable data with central character $\chi$ of `Archimedean`.
Use the raw stable orbital sum over a chosen finite transversal of the
rational orbits in each regular geometric class, with measures on the
full stabilizer quotients upstairs.

Fix regular elements $d_i$, transversals $T_i$ and complex numbers $v_i$.
Take a finite subset $s$ of the index set and an open set $U$ containing
every $\pi(d_i)$ for $i\in s$. The statement characterizes existence of
a smooth auxiliary test $g$ of compact projected support whose nonzero
locus lies in $\pi^{-1}(U)$ and which satisfies
$$
SO(d_i,T_i,g)=v_i\qquad(i\in s).
$$
The necessary and sufficient condition is that for every $i,j\in s$ and
$c\in C(F)$ such that the central translate $c d_i$ is geometrically
twisted conjugate to $d_j$,
$$
v_j=\chi(c)^{-1}v_i.
$$
In particular, if some such translation fixes the class and has nontrivial
character, that value must be zero. Repeated classes are allowed.

The statement is an internal archimedean counterpart of the finite
interpolation problem in `SimultaneousTransfer.StableInterpolation`.
Covariance gives necessity. For sufficiency, projected compactness along
each orbit and the localization in `CentralAverageStatement` suggest
cutting off a function of value one near a single projected point.
The covariance condition controls its sign along the relevant fiber
and permits corrections one class at a time. The conclusion concerns
each finite system separately and gives no uniform bound as it grows.
