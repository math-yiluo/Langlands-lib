# Finitely many rational classes in a regular stable class

`stableRepresentatives` proves
[`StableRepresentativesStatement`](Auxiliary.md). Let $F$ be a
nonarchimedean local field of characteristic zero, $J$ a quasi-split
connected reductive group over $F$, $\varphi$ a geometrically inner
automorphism of $J$ and $p\in J(F)$ a regular point. Then the rational
points $q$ of the geometric twisted class of $p$ fall into finitely many
$J(F)$-classes, and these classes have regular representatives.

Twisted conjugation is $x\cdot y=x^{-1}y\varphi(x)$, and $q$ lies in the
geometric class of $p$ when $q_K=x^{-1}p_K\varphi_K(x)$ for some
$x\in J(K)$, where $K=\overline F$ is the algebraic closure. As in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.2.1, p. 28, the stable class of a strongly regular point is the
set of rational points of its geometric class. The finiteness is the
usual argument through the first Galois cohomology of the centralizer.
The proof below follows it.

## The centralizer

Write $A_p=\operatorname{Int}(p)\circ\varphi$ (`adjointAt φ p`). A
[regular model](Source.md) $m$ for $p$ supplies a commutative group $Z$
over $F$ with a closed embedding $i:Z\to J$ representing the fixed
subgroup of $A_p$. A point $y\in J(K)$ satisfies $y\cdot p_K=p_K$ exactly
when $A_{p,K}(y)=y$ (`conj_eq_self_iff`). The fixed subgroup commutes with
base change (`FiniteOrderFixed.endomorphismFixedSubgroup_baseChange`), so
such $y$ are exactly the points of $i(Z(K))$ (`mem_range_of_fixed`), and
$i$ is injective on $K$-points (`map_injective`).

Since $\varphi$ is geometrically inner, the module
[`StableCentralizer`](StableCentralizer.md) shows that $Z$ is a torus
(`full_torus`). It also shows that every rational point of the geometric
class of $p$ has a regular model (`regular_of_geometric`).

## The cocycle of a rational point

Let $q$ be rational and $q_K=x\cdot p_K$. Since $p$ and $q$ are rational,
$\sigma(x)\cdot p_K=q_K$ for every $\sigma\in\operatorname{Gal}(K/F)$
(`conj_gal_eq`), so $x\sigma(x)^{-1}$ fixes $p_K$ (`conj_mul_inv_gal`).
Hence $x\sigma(x)^{-1}=i(c_\sigma)$ for a unique $c_\sigma\in Z(K)$.
`exists_cocycle` checks that $c$ is a Galois 1-cocycle,
$c_{\sigma\tau}=c_\sigma\,\sigma(c_\tau)$, and that it is trivial on the
subgroup fixing a finite extension of $F$ over which $x$ is defined. This
is the notion `IsFiniteGaloisCocycle` of the
[torus cohomology statement](../../GroupScheme/Rational/LocalTorusH1FinitenessStatement.md).
The lifting through $i$ is the lemma `lift_cocycle`.

## Cohomologous cocycles give rational conjugacy

`conj_of_common_representative` takes $q_K=x\cdot p_K$ and
$q'_K=x'\cdot p_K$ whose cocycles are cohomologous to one cocycle $r$:
\[
 x\sigma(x)^{-1}=i\bigl(t^{-1}r_\sigma\sigma(t)\bigr),\qquad
 x'\sigma(x')^{-1}=i\bigl(t'^{-1}r_\sigma\sigma(t')\bigr)
\]
with $t,t'\in Z(K)$. Put $Y=x^{-1}i(t)^{-1}$ and $Y'=x'^{-1}i(t')^{-1}$.
A computation in $J(K)$ gives $\sigma(Y)=Y\,i(r_\sigma)$ and likewise for
$Y'$, so $YY'^{-1}$ is fixed by every $\sigma$. As $F$ is perfect, $K/F$
is Galois, and `TorusTransporter.exists_rationalExtend_of_fixed` in
[the transporter descent](../../GroupScheme/Rational/MaximalTorusTransporterDescentProof.md)
gives $g\in J(F)$ with $g_K=YY'^{-1}$. Since $i(t)$ and $i(t')$ fix
$p_K$,
\[
 g_K\cdot q_K=Y'^{-1}\cdot(Y\cdot q_K)=Y'^{-1}\cdot p_K=x'\cdot p_K=q'_K ,
\]
and injectivity of $J(F)\to J(K)$ (`ext_injective`, from the affine
structure of $J$) gives $g\cdot q=q'$.

## Finiteness and the transversal

Because $Z$ is a torus, `localTorusH1Finiteness` in
[its proof module](../../GroupScheme/Rational/LocalTorusH1FinitenessProof.md)
gives finitely many cocycles $r_1,\dots,r_n$ such that every finite Galois
cocycle of $Z$ is cohomologous to one of them. `exists_finite_family`
chooses, for each $a$, a rational point $s_a$ of the geometric class whose
cocycle (for some conjugator) is cohomologous to $r_a$, or $s_a=p$ when
there is none. Every rational point $q$ of the class has a cocycle
cohomologous to some $r_a$. Then $s_a$ is a genuine choice, and the
previous section makes $q$ rationally conjugate to $s_a$.

`stableRepresentatives_of_family` turns this finite covering family into a
transversal. Rational conjugacy of the points $s_a$ is an equivalence
relation on $\{1,\dots,n\}$. For each $a$ the least index $m(a)$ in its
class represents it, and the representatives are the points $s_{m(a)}$.
Two of them that are rationally conjugate have the same least index, so
they are equal. Each is regular by `regular_of_geometric`.

`stableRepresentatives_of_model` assembles these steps from a regular
model at $p$. A connected reductive group is smooth and affine over $F$,
which the cocycle lemmas use. The theorem `stableRepresentatives`
takes the regular model from the regularity of $p$ and the connected
reductive structure from quasi-splitness.

## Auxiliary lemmas

`geometricConjugate_iff` rewrites `geometricConjugate` in terms of the
extension map $J(F)\to J(K)$. `twistK_conj`, `gal_comp`, `gal_conj` and
`conj_ext` say that twisted conjugation over $K$ is
$y\mapsto x^{-1}y\varphi_K(x)$, commutes with the Galois action, and
restricts to twisted conjugation over $F$.
