# The first Tamagawa ratio

`TamagawaVolumeStatement` isolates the counting and integration in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.7.12, pp. 904–907, in particular (3)–(8) and (13)–(14).

Write $F\xrightarrow{f} A\xrightarrow{g} T$ for the last three terms
in (3), exact at $A$. Here the letters stand for the abelian groups
$E(I^\star,G;-)$ with arguments the ground field, the adeles, and the
adeles modulo the ground field. Take the integral subgroup $K$ of $A$
outside $V$, with trivial coordinates at $V$. Its image $L=g(K)$ is
measurable and of finite index. The parameter count of VII.7.11 enters
as $|P|=[T:L]$.

The set $U$ is finite and nonempty. Use the equal-fibre description
of (7), taking $\pi:U\to U_{\rm ab}=f^{-1}K$ with every fibre equivalent
to a fixed nonempty finite set $W$. In the application $W$ represents
the kernel in the fibre product calculation on p. 907. In the coordinates
of (8) take $B=\{x\in U:f(\pi x)=1\}$, the preimage of $B_{\rm ab}$.

Use measures $\mu,\nu$ on $A,T$, with $\nu$ finite and left invariant.
Compatibility with counting measure on the discrete kernel is used on
the single subgroup $K$ in the form
\[
 \mu(K)=\int_T |\{a\in K:g(a)=t\}|\,d\nu(t).
\]
The three numerical inputs are the product normalization (6),
$\tau_G\ne0$ and the total volume (14) from Labesse. With
$C_v=(I^\star/\bar G^\star)(F_v)$ and $d=d(I^\star,G)$ these give
\[
 \mu(K)\prod_{v\in V}|C_v|=1,\qquad
 \nu(T)\tau_G=\tau_I|B|d .
\]
All volumes in the statement are real values of measures.

The conclusions give $|U|=|\ker(g|_K)||B|$ and
$\nu(L)|U|=\mu(K)|B|$, combining (5) and (13), and then
\[
 \frac{|P|}{|U|}=\frac{\tau_I}{\tau_G}d\prod_{v\in V}|C_v|.
\]
This implication uses the given arithmetic descriptions of the fibres
and measures. The local normalization of the integral subgroups and the
comparison of twisted forms giving equal fibre sizes are separate inputs.
