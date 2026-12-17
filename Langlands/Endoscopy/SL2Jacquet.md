# Continuation of the Whittaker integral on SL₂

In AGIKMS v3, §1.8.1, p. 27 and §2.7, p. 58, the Jacquet functional means
the holomorphic continuation of the integral. `stableOmega` implements a
rank-one construction. The nontriviality of the additive character gives a
$t$ with $\psi(t)\ne1$, as proved in `exists_shift`. Put

$$
D_t f(g)=f(g)-f(g n(t)),\qquad
\Omega^{\rm st}(f)=\Omega(D_t f)/(1-\psi(t)).
$$

On the chart this subtracts the translate by $+t$. The negative phase in
$\Omega$ therefore gives the factor $1-\psi(t)$. For a section, $D_t f$
vanishes at the identity, so its chart function is compactly supported.
Its integral vanishes by translation on a sufficiently large compact open
additive subgroup containing $t$ and the support. The Fourier transform
therefore vanishes near zero. This gives the support restriction needed
for the calculation on tests.

`JacquetStatement` states this reduction over a nonarchimedean local field
with self-dual measure. It includes the formula for every shift (hence
independence of the eligible shift), agreement with the absolutely convergent
integral when defined, Whittaker equivariance, nonzero linearity on each
induced space and entire variation on `IsFamily`. These are internal
continuation assertions, stated here without their proof.
