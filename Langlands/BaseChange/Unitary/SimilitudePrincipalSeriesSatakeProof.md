# Calculating the eigenvalue on the spherical line

`principalSeriesSatake` establishes the principal series calculation used in the Satake comparison of Labesse (1990), Proposition 9, pp. 527–528.

For the integration formula, `principalSeriesBorel_isIwasawa` gives integrality of the torus projection of an integral Borel element. Thus $tu\in K$ for a torus element $t$ and radical element $u$ exactly when both belong to $K$. Iwasawa decomposition, this splitting and the level volume identities give the hypotheses of `HarishChandraSchwartz.integral_eq_integral_compact_levi_unipotent`. For a right $K$-invariant integrand the compact integral contributes a factor of one.

Let $v$ be fixed by $K$ and $L$ be evaluation at the identity. The function $g\mapsto f(g)L(\pi(g)v)$ is continuous with compact support by smoothness and the support of $f$. It is right $K$-invariant. By `Hecke.integratedAction_dual` its integral equals $L(\pi(f)v)$. At $tu$ the coefficient is $\delta_B^{1/2}(t)\chi(t)L(v)$ by the induction covariance formula applied to $(tut^{-1})t$. The modulus agrees with the one in the Satake transform by `principalSeriesBorel_modulus`. Integration gives $L(\pi(f)v)=\mathcal S(f)(\chi)L(v)$.

The left invariance of $f$ puts $\pi(f)v$ in the fixed space. The difference from $\mathcal S(f)(\chi)v$ therefore belongs to that space and vanishes at one. By `eval_one_ne_zero_of_mem_fixedVectors` it is zero.
