# The geometric projection for the relative invariant

In the [lattice description of $s_U$](InnerForm.md) from Langlands–Shelstad
(1987), §3.4, p. 26, the character must be trivial on the cocharacters of
the image of the inverse graph of a geometric comparison $\varphi$ of the
preimage tori. Let $l,r$ denote the two maps to the quotient $U$.
`Weil.LS.projection` constructs an integral map $p$ on geometric
cocharacters with
$$
  p(l_*a+r_*b)=\varphi a+b.
$$
The proof assumes that $\varphi$ is realized on cocharacter evaluations
by conjugation. It requires no Galois equivariance of $\varphi$.

If $(l_*a+r_*b)(w)=1$, the two evaluations $a(w), b(w)$ map to inverse
central elements in the simply connected group. Conjugation fixes these
elements, so $(\varphi a+b)(w)=1$.

By [`exists_section_nsmul_of_onto`](../Rigid/TorusPointFactorization.md)
there are $n>0$ and integral maps $s_1,s_2$ with
$l_*s_1+r_*s_2=n\,\mathrm{id}$. For $y\in X_*(U_K)$ put
$Qy=\varphi(s_1y)+s_2y$. The previous calculation on $n$-th roots of
unity shows that $Qy$ is divisible by $n$. The target lattice is
torsion-free, so $p(y)=Qy/n$ is uniquely defined and additive.

For $y=l_*a+r_*b$, apply the same calculation on all units to
$(s_1y-na,s_2y-nb)$. This gives $Qy=n(\varphi a+b)$, as desired.
In particular $p$ kills $r_*\varphi-l_*$ and hence also the saturation
of its image, again by torsion-freeness.
