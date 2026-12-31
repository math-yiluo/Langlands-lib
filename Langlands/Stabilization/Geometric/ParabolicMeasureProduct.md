# Local factors of a parabolic measure

`ParabolicMeasureProductStatement` is a measure-theoretic step in comparing
orbital integrals with constant terms. It is derived from the normalization
and induction problem in Arthur, *A stable trace formula I. General
expansions*, §1, pp. 16–22, especially (1.4), (1.6) and (1.7).

Let $I$ be finite. The measure $m$ on $L$ has product coordinates
$p_*m=\bigotimes_i l_i$. The radical and compact variables have measures
$\bigotimes_i du_i$ and $\bigotimes_i dk_i$. All three families of local
measures are σ-finite. Use measurable maps $j,a,b$ from the three spaces
to the Levi, radical and compact subgroups of a measurable group $G$.
Let $\rho$ be `parabolicMeasure` for the three image measures.

Assume a measurable embedding $e:G\to\prod_i H_i$ in whose coordinates
`parabolicOrbitMap` applied to $((j(x),a(y)),b(z))$ has $i$th component
$f_i((p(x)_i,y_i),z_i)$, with $f_i$ measurable. Put
$\omega_i=(f_i)_*((l_i\otimes du_i)\otimes dk_i)$. For measurable $s_i$,

$$
\rho\left(e^{-1}\left(\prod_i s_i\right)\right)=\prod_i\omega_i(s_i).
$$

Suppose $e_*n=\bigotimes_i\nu_i$ for a measure $n$ on $G$ and σ-finite
measures $\nu_i$ each having a measurable set of positive finite mass.
For a finite scalar $t>0$, the identity $\rho=t n$ is equivalent to the
existence of a unique family of finite positive scalars $c_i$ with
$\prod_i c_i=t$ and $\omega_i=c_i\nu_i$ for all $i$. The rectangle
identity itself requires no σ-finiteness assumption on the image measures
$\omega_i$. The coordinate maps and the product law for $n$ are hypotheses.
