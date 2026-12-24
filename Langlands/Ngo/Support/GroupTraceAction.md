# The abelian factor and its trace action

This specializes the cap construction of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.4.1–7.4.2, and the freeness argument of Proposition 7.5.1 to a group acting on itself. The product alternative at the start of §7.8, printed p. 132, motivates keeping track of translations on this factor.

Let $G$ be a smooth proper geometrically connected commutative group of dimension $d$ over an algebraically closed field of positive characteristic different from $\ell$. Assume that for each ample bundle on $G$ its first Chern class has nonzero $d$-th power for some trivialization of the Tate twist. Take a product with projections $p,q$ from $Z=G\times G$, and write $m$ for multiplication. Put

$$
W=H^{-1}_c(G,\overline{\mathbf Q}_\ell(d)[2d]),\qquad P=\bigoplus_i H^i_c(G,\overline{\mathbf Q}_\ell).
$$

`GroupTraceActionStatement` says that both spaces are finite dimensional, $\dim W=2d$, and each geometric translation acts trivially on $P$. There is a linear family of operators $D\colon W\to\operatorname{End}(P)$ making $P$ a free module over $\Lambda W$ with $D_v$ as the action of the generator $v$.

`IsGroupCapTrace` specifies the operators in proper cohomology. With $e$ the comparison from degree $2d-1$ cohomology to $W$ for a chosen Tate trivialization, the operator takes $x$ to the integral along $m$ of $p^*(e^{-1}v)\smile q^*x$. The trace is normalized by the comparison in the cartesian coordinates $(p,m)$, using the same trivialization. This gives the action on a possible first factor of a product. An application to a particular fibre still requires the product comparison and the calculation of its generators.
