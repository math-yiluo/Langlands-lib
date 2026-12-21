# The regular elliptic sum for SL₂ in determinant coordinates

`LabesseLanglandsStatement` expresses the regular part of the passage
from (5.7) to (5.9) on printed pp. 755–756 of Labesse–Langlands. Use
$G=\mathrm{SL}_2$ and trivial auxiliary centre, as on p. 755. Choose
one [presentation of each quadratic extension](TraceIndex.md) $E/F$.
Let $b_t$ be the geometric class of nonsplit trace $t$. Write $R_b$
and $A_b$ for the rational and adelic conjugacy classes in $b$ and
$\ell_b$ for localization.

`Weights` assigns a complex number $W_b(a)$ to each $a\in A_b$.
For the orbital interpretation take
$W_b(a)=\operatorname{vol}(T(F)\backslash T(\mathbb A))\,O_a(f)$,
where $T$ is the norm-one torus of the trace field and the centralizer
measure in the quotient integral agrees with the one in the volume.
The identity concerns arbitrary weights satisfying
$\sum_t\sum_{a\in A_{b_t}}|W_{b_t}(a)|<\infty$. Thus it includes the
case of finite support. It does not establish convergence of orbital
integrals or construct transfer.

## The two sums at a stable class

The rational contribution of (5.7) and the unsigned adelic sum are
$$
R(b)=\sum_{c\in R_b} W_b(\ell_b c),\qquad
S(b)=\sum_{a\in A_b} W_b(a).
$$
For a regular $z\in T_E(F)$ of trace $t$, `HasTorusTerms` prescribes
the nontrivial character term
$$
U(E,z)=\sum_{a\in A_{b_t}}\chi_{E/F}(\det g_a) W_{b_t}(a),
$$
using the [determinant labels and arithmetic Artin sign](Determinant.md)
based at the matrix of $z$. Here $g_a$ transports that matrix to an
adelic representative of $a$. The equation is required for every such
labelling. The statement gives existence and uniqueness of $U$ and
the identity
$$
2R(b_t)=S(b_t)+U(E,z).
$$
Indeed the two-character average is the indicator of the image of
localization and each rationally represented adelic class occurs once.
In particular $U$ is constant on each trace fibre, even when the two
base matrices are different rational classes.

## Summing the torus terms

`TorusDatum E` uses the [global coefficient dictionary](../../Coefficient/SL2Coefficient.md)
for the adjoint matrix datum attached to the fixing subgroup of $E$.
Such data exist simultaneously for all $E$. For every realization
in the specified coordinates the statement gives
$$
\begin{aligned}
\iota(G,T_E)
 &=\tau_1(G)\tau_1(T_E)^{-1}|\mathrm{Out}|^{-1}
   =\tfrac14=\texttt{labesseLanglandsFactor},\\
\sum_t R(b_t)
 &=\tfrac12\sum_t S(b_t)
   +\sum_E\iota(G,T_E)\sum_{z\in T_E(F)}' U(E,z).
\end{aligned}
$$
The prime excludes the two central points. The first divisor of two
comes from the character average. The second comes from replacing each
trace by the two regular torus elements above it. The statement includes
summability of both trace sums, the whole family $U$ and the weighted
outer sum over fields. In the orbital convention above $U$ already
includes the torus volume of (5.9). For a matched torus function the
signed orbital sum is the term to identify with the corresponding
transfer value times that volume.

## Sources

* Labesse and Langlands, *L-indistinguishability for SL(2)*,
  `labesse-langlands-1979-l-indistinguishability-sl2`,
  `fa8caeff1c665eda645902d9c60c682347b141700a73d5f033c5fd0bb956745c`,
  §5, pp. 755–756, (5.7)–(5.9), the character average and the two
  representatives per stable class.
* Kottwitz, *Stable trace formula: elliptic singular terms*,
  `kottwitz-1986-elliptic-singular-terms`,
  `149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`,
  §9.4, p. 393, and §9.6, pp. 394–395, in particular (9.6.4)
  and (9.6.5), for the coefficient and the character expansion.
