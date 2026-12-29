# Inducing forms from constant terms with vanishing smaller terms

`CuspidalHeightSectionStatement` supplies the inducing-space membership
needed to study fixed heights of a constant term in discrete spectral
estimates. It is a consequence of transitivity of constant terms, automorphy
of normalized height sections and the bound on the truncated Levi boundary.

Fix induction data `D` over a number field $F$, a standard parabolic family
and one of its indices $J$. Write $P_J=M_J U_J$ and $K=\mathtt{D.K}$.
Assume Iwasawa decomposition with $K$ at $P_J$ and the minimal parabolic,
and maximal compactness of the inverse image of $K$ on every standard Levi.
Let $\varphi$ be the evaluation of a continuous rational function,
automorphic for the given data and the archimedean compact induced by $K$.
Suppose $C_I\varphi=0$ for every standard $I<J$.

For any $b$ in the real character dual of $P_J$, take
$u_b=\mathtt{heightSection}(C_J\varphi,b)$. At $g$ this is the value
of $C_J\varphi$ at $ag$ times $\delta_{P_J}(a)^{-1/2}$, where $a$ in the
positive split component shifts the Iwasawa height of $g$ to $b$. Then

* $C_I u_b=0$ for every $I<J$.
* $u_b$ belongs to the submodule `inducingForms` for the standard
  presentation of $P_J$.
* For the adelic Levi embedding $j$, the values $u_b(j(m)k)$ are bounded
  uniformly over $m\in M_J(\mathbb A_F)^1$ and $k\in K$. The bound may
  depend on $b$ and on the original form.

The key observation is that the shift to $b$ stays fixed along each of
the smaller radical integrals. Thus the vanishing of the lower constant
terms survives the shift. Relative truncation then fixes $u_b$, so the
norm-one bound applies directly and gives the required square integrability
on the compact times the norm-one rational quotient.
