# Rank-one Bruhat identities for the canonical root lifts

The module `Langlands.Covering.KazhdanPatterson.KPRankOneBruhat` proves the
rank-one Bruhat identity for the canonical lifts of root elements to a central
extension of finite exponent of \(\mathrm{SL}_m(F)\), and transfers the lifts
and the identity to a cover of \(\mathrm{GL}_r(F)\) with coefficients in
\(\mu_n(F)\) through the part of the cover over determinant-one matrices.

## Special-linear part

Let \(q\colon W\to\mathrm{SL}_m(F)\) be surjective with central kernel killed
by \(e\), where \((e:F)\neq0\). For \(i\neq j\) write \(u(a)\) for
`transvectionPowerLift e hq hij a`, the \(e\)-th power of a lift of
\(1+e^{-1}aE_{ij}\), and \(\bar u(a)\) for the same lift for the reversed pair
\((j,i)\). The Weyl lift `rootWeylPowerLift` is
\(w(t)=u(t)\,\bar u(-t^{-1})\,u(t)\) and the coroot lift
`rootCorootPowerLift` is \(h(t)=w(t)\,w(1)^{-1}\), for \(t\in F^\times\).

- `transvectionPowerLift_add`, `_zero`, `_neg`: \(a\mapsto u(a)\) is a
  homomorphism from the additive group of \(F\) (it is the homomorphism
  `transvectionPowerHom`).
- `transvectionPowerLift_symm_eq`: for \(c\in F^\times\),
  \(\bar u(c)=u(c^{-1})\,w(-c^{-1})\,u(c^{-1})\). This is the definition of
  \(w(-c^{-1})\) solved for its middle factor.
- `rootCorootPowerLift_conj`: \(h(y)\,u(a)\,h(y)^{-1}=u(y^2a)\). The image of
  \(h(y)\) is the diagonal matrix with \(y\) at \(i\) and \(y^{-1}\) at \(j\),
  which conjugates \(1+aE_{ij}\) to \(1+y^2aE_{ij}\), and conjugation preserves
  the canonical lifts (`conj_transvectionPowerLift`).
- `transvectionPowerLift_bruhat`: if \(c,d\in F^\times\), \(b\in F\) and
  \(d=1+cb\), then
  \[
    u(-b/d)\,\bar u(c)\,u(b)\,\bar u(-c/d)=h(-c^{-1})\,h(-d c^{-1})^{-1}.
  \]
  In \(\mathrm{SL}_2\) both sides are \(\operatorname{diag}(d^{-1},d)\).

Proof of the Bruhat identity: rewrite both opposite root elements by
`transvectionPowerLift_symm_eq`, with \((-c/d)^{-1}=-d/c\). The root elements
between the two Weyl lifts have parameters \(c^{-1}\), \(b\) and \(-d/c\),
which add up to \(0\) because \(d=1+cb\); the two root elements on the left
combine to \(u(c^{-1}d^{-1})\). Since \(w(-t)=w(t)^{-1}\)
(`rootWeylPowerLift_neg`), the product of the two Weyl lifts is
\(w(-c^{-1})\,w(-dc^{-1})^{-1}=h(-c^{-1})\,h(-dc^{-1})^{-1}\). Finally
`rootCorootPowerLift_conj`, applied to both coroot lifts, moves the last
root element \(u(-d/c)\) to the left of the coroot ratio as
\(u(-c^{-1}d^{-1})\), which cancels \(u(c^{-1}d^{-1})\). Only the group
relations above are used; no centrality beyond the hypotheses on \(q\) is
needed.

## The cover of the general linear group

Let \(\sigma\) be a central cocycle of \(\mathrm{GL}_r(F)\) with values in
\(\mu_n(F)\) and let \(p\) be the projection of its extension
\(\widetilde G\).

- `kpDetOnePreimage σ` is the subgroup of \(\widetilde G\) of elements whose
  image has determinant \(1\), and `kpDetOneProjection σ` is the surjective
  homomorphism from it to \(\mathrm{SL}_r(F)\). Its kernel is central
  (`kpDetOneProjection_ker_le_center`) and killed by \(n\)
  (`kpDetOneProjection_ker_pow`), so the special-linear results apply with
  \(e=n\).
- `kpCanonicalRootLift σ hij a` and `kpCorootLift σ hij x` are the canonical lifts
  \(u(a)\) and \(h(x)\) for this projection, regarded as elements of
  \(\widetilde G\). When \((n:F)\neq0\) they lie over the transvection
  \(1+aE_{ij}\) (`projection_kpCanonicalRootLift`) and over the diagonal matrix
  `diagonalUnits (kpRootDiagonal i j x)` (`projection_kpCorootLift`).
- `kpCanonicalRootLift_add`, `_zero`, `_neg` and the homomorphism `kpCanonicalRootLiftHom`.
- `kpCanonicalRootLift_conj`: if conjugation by the image of \(x\in\widetilde G\)
  sends \(1+aE_{ij}\) to \(1+daE_{kl}\) for every \(a\), then conjugation by
  \(x\) sends \(u_{ij}(a)\) to \(u_{kl}(da)\). Here \(x\) need not lie over a
  determinant-one matrix: conjugating a determinant-one lift of
  \(1+n^{-1}aE_{ij}\) gives a determinant-one lift of \(1+n^{-1}daE_{kl}\),
  and the canonical lifts are \(n\)-th powers of such lifts
  (`transvectionPowerLift_eq_pow`).
- `kpCanonicalRootLift_eq_of_hom`: every homomorphism from the additive group of \(F\)
  to \(\widetilde G\) lifting \(a\mapsto 1+aE_{ij}\) takes the values
  \(u_{ij}(a)\). It lands in the determinant-one part, where
  `transvectionPowerLift_eq_of_hom` applies.
- `kpCanonicalRootLift_bruhat`: the Bruhat identity above in \(\widetilde G\).
- `KPCorootSectionDefect σ hij` is the condition
  \[
    h(x)\,h(y)=\sigma\bigl(\alpha^\vee(x),\alpha^\vee(y)\bigr)\,h(xy)
    \qquad(x,y\in F^\times),
  \]
  where \(\alpha^\vee(x)\) is the diagonal matrix of `kpRootDiagonal i j x`
  and the coefficient is embedded in the centre. It says that \(h\) has the
  same multiplicative defect as the cocycle section \(s\) on the coroot.
- `kpCorootLift_pow_eq_sectionMap`: under this condition
  \(h(y^n)=s\bigl(\alpha^\vee(y)^n\bigr)\) for every \(y\in F^\times\).

Proof of the last statement: \(\kappa(x)=h(x)\,s(\alpha^\vee(x))^{-1}\) lies
over the identity, hence is central. Comparing the defect condition with the
cocycle identity \(s(g)s(g')=\sigma(g,g')\,s(gg')\) and using centrality of
\(\kappa\) and of the coefficients shows that \(\kappa\) is multiplicative.
So \(\kappa(y^n)=\kappa(y)^n\), and this is \(1\) because the kernel of the
projection is killed by \(n\).

## Source

The cover of \(\mathrm{GL}_r(F)\), its section on the Bruhat cells built from
the lift \(\lambda\) of the upper unipotent group, and the twisted cocycles
\(\sigma^{(c)}\) are those of D. A. Kazhdan and S. J. Patterson,
*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
[doi:10.1007/BF02698770](https://doi.org/10.1007/BF02698770), § 0.1, pp. 40–41
(PDF pp. 7–8). The rank-one computation of the composite of two intertwining
operators in § I.2, p. 68 (PDF p. 35), works in a copy of
\(\mathrm{GL}_2\) and uses the lifts of the elements
\(\operatorname{diag}(x,x^{-1})\). The identity proved here and the defect
condition are worked out for the Lean definitions.
