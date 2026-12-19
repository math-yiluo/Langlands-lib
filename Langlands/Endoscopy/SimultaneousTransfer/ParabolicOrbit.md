# Normalized parabolic descent of a twisted orbital integral: proof

`Langlands.Endoscopy.SimultaneousTransfer.parabolicOrbit` proves
[`ParabolicOrbitStatement`](ParabolicIntegral.md): for a parabolic chart
$P$ from the twisted space $Y$ of $M$ to the twisted space $X$ of $G$, with
the Iwasawa measure convention (`P.Iwasawa`: $dg$ is the image of
$dm\,du\,dk$ under $(m,u,k)\mapsto i(m)uk$), compatible quotient
measures on $A\backslash M$ and $H\backslash G$ for subgroups $A$, $H$
identified by $i$, the commutator Jacobian $a$ along the Levi orbit of $p$
and discriminant scalars with $d_G=d_M\,\mathrm{root}(p)\,a$,

$$
 d_M\,O^M_A\bigl(p,\ \omega\circ i,\ f_P\bigr)=d_G\,O^G_H\bigl(j(p),\ \omega,\ f\bigr)
$$

for every continuous character $\omega$ trivial on $U$ and every
Schwartz–Bruhat $f$ whose ambient weighted orbit function is integrable.
Here $f_P$ is `P.constant ω f` and $O$ is `orbital`. The conventions and
sources (Mœglin–Waldspurger vol. 1, I.2.4 and I.3.1; Waldspurger 2012,
§5.4) are those of the statement page. The proof uses the function
`P.constant ω f` directly and does not use `ParabolicTestStatement`.

## Three conjugation identities

The namespace `ParabolicChart` contains three algebraic lemmas, valid in
any parabolic chart.

- `conj_i`: $i(m)^{-1}j(y)i(m)=j(m^{-1}ym)$. This is the compatibility of
  $j$ with both actions (`P.left`, `P.right`) and $i(m^{-1})=i(m)^{-1}$.
- `conj_U`: for $u\in U$,
  $u^{-1}j(y)u=j(y)\,c_y(u)$ with $c_y(u)=(\mathrm{Ad}_{j(y)})^{-1}(u^{-1})\,u$,
  the right unipotent coordinate `P.commutator y u`. Put
  $w=(\mathrm{Ad}_{j(y)}|_U)^{-1}(u^{-1})$. By `P.restrict`,
  $\mathrm{Ad}_{j(y)}(w)=u^{-1}$, and the defining property of the twisted
  adjoint automorphism, $j(y)\,w=\mathrm{Ad}_{j(y)}(w)\,j(y)$, gives
  $u^{-1}j(y)=j(y)\,w$. Right multiplication by $u$ finishes.
- `conj_iuk`: combining the two through
  $(xy)^{-1}\delta(xy)=y^{-1}(x^{-1}\delta x)y$,

  $$
   (i(m)uk)^{-1}\,j(p)\,(i(m)uk)=k^{-1}\,j(y)\,c_y(u)\,k,\qquad y=m^{-1}pm.
  $$

## The case of a character nontrivial on $H$

Since $e:A\to H$ is surjective with $e(a)=i(a)$, the character $\omega$ is
trivial on $H$ exactly when $\omega\circ i$ is trivial on $A$. If it is
not, `weightedOrbit` is zero on both sides by definition, so both orbital
integrals vanish and the identity is $0=0$.

## The case of a character trivial on $H$

Write $F$ for the ambient weighted orbit function, so
$F(Hg)=\omega(g)f(g^{-1}j(p)g)$, and $W$ for the Levi one,
$W(Am)=\omega(i(m))\,f_P(m^{-1}pm)$.

**Quotient measure.** `ParabolicChart.quotientMeasure` gives
$\nu_H=q_*(\nu_A\otimes du\otimes dk)$ for the map
$q(Am,(u,k))=H\,i(m)uk$ (`quotientProductMap`), which is continuous and
hence measurable. The hypothesis that $F$ is $\nu_H$-integrable provides
its almost everywhere strong measurability, so the change of variables
`integral_map` and `integrable_map_measure` show that $F\circ q$ is
integrable for the product measure with the same integral. Fubini
(`integral_prod`) then gives

$$
 O^G_H(j(p),\omega,f)=\int_{A\backslash M}\int_{U\times K}
 F\bigl(H\,i(m)uk\bigr)\,du\,dk\,d\nu_A(Am).
$$

The σ-finiteness needed here comes from regularity of $\nu_A$ on the
locally compact second-countable space $A\backslash M$, from the Haar
measure on the closed subgroup $U$ and from compactness of $K$.

**Inner integral.** Fix a representative $m$ and put $y=m^{-1}pm$. Since
$\omega$ kills $U$, `conj_iuk` gives, pointwise on $U\times K$,

$$
 F\bigl(H\,i(m)uk\bigr)=\omega(i(m))\,g\bigl(c_y(u),k\bigr),\qquad
 g(v,k)=\omega(k)\,f\bigl(k^{-1}\,j(y)v\,k\bigr).
$$

The function $g$ is continuous: $\omega$ is continuous, $f$ is locally
constant, hence continuous, and both actions are continuous by `P.ambient`. The map $c_y$ is
continuous. The hypothesis `P.Jacobian p a`, applied to $m$, gives
$(c_y)_*du=a^{-1}du$ and $\mathrm{root}(y)=\mathrm{root}(p)$. Hence
$(c_y\times\mathrm{id})_*(du\otimes dk)=a^{-1}(du\otimes dk)$
(`Measure.map_prod_map`, `Measure.prod_smul_left`), and

$$
 \int_{U\times K}F\bigl(H\,i(m)uk\bigr)\,du\,dk
 =\omega(i(m))\,a^{-1}\int_{U\times K}g\,du\,dk.
$$

By definition $f_P(y)=\mathrm{root}(y)\int_{U\times K}g\,du\,dk$, so the
right side equals $(a\,\mathrm{root}(p))^{-1}\,W(Am)$. The identity holds
for every point of $A\backslash M$, with no exceptional set.

**Conclusion.** Integrating over $A\backslash M$,
$O^G_H(j(p),\omega,f)=(a\,\mathrm{root}(p))^{-1}\,O^M_A(p,\omega\circ i,f_P)$.
Multiplying by $d_G=d_M\,\mathrm{root}(p)\,a$ and cancelling, with
$a>0$ from `P.Jacobian` and $\mathrm{root}(p)>0$ from `P.positive`, gives
the stated identity.

## Scope

The proof does not need integrability of the Levi weighted orbit function:
the two integrands over $A\backslash M$ agree at every point after
multiplication by the constant $(a\,\mathrm{root}(p))^{-1}$, so their
Bochner integrals agree. The theorem proves the identity of the statement;
the commutator Jacobian and the discriminant relation enter only as the
hypotheses `P.Jacobian p a` and $d_G=d_M\,\mathrm{root}(p)\,a$, and this
file does not verify them geometrically.
