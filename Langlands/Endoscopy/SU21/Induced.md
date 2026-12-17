# Normalized induction and the two Jacquet integrals

The definitions follow Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §2.7, printed pp. 59–61, especially p. 60
before Proposition 2.7.4. The registered PDF is
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

Use the [matrix group and coordinates](Coordinates.md) for a separable
quadratic extension $E/F$. The subgroup `normOne F E` consists of units
$a$ with $a\bar a=1$. The homomorphism `ratio F` sends $a$ to
$a/\bar a$ in this subgroup. For compatible module topologies the
involution is continuous by linearity, yielding `barHom`. Thus for
continuous characters $\chi$ of $E^\times$ and $\mu$ of $E^1$ with
values in $\mathbf C^\times$, `baseChange μ` is
$\widetilde\mu(a)=\mu(a/\bar a)$ and `inducingChar χ μ` is
$\chi\widetilde\mu^{-1}$. The character `reflected F χ` is
$a\mapsto\chi(\bar a)^{-1}$.

For a characteristic-zero nonarchimedean local field $E$,
`Langlands.Endoscopy.SU21.induced s χ μ` is the complex subspace of
locally constant functions on $G=\mathrm{SU}(2,1)(F)$ satisfying
$$
 f(m(a)n(b,c)g)=\chi(a)\mu((a/\bar a)^{-1})|a|_E^{s+1}f(g).
$$
The inverse ratio is precisely the middle entry of $m(a)$. The topology
on $G$ comes from its inclusion in the general linear group. The space is
closed under addition and scalar multiplication by the pointwise law.
Unitarity is a hypothesis for subsequent analytic results.

With $f_g(b,c)=f(\widetilde w^{-1}n(b,c)g)$ (`cell`), the expressions
`intertwine` and `whittaker` are respectively
$$
 (Jf)(g)=\int_E\int_{E_0} f_g(b,c)\,dc\,db,\qquad
 \Omega(f)=\int_E\int_{E_0} f_1(b,c)\psi_E(-b)\,dc\,db .
$$
Both accept arbitrary additive Haar measures. In the application these
are self-dual for $\psi_E=\psi_F\circ\mathrm{Tr}_{E/F}$ and
$\psi_F\circ\beta$. These are raw iterated Bochner integrals. Convergence,
mapping into the reflected induced space and continuation require separate
results.
