# Rational classes in a Levi orbit

`Langlands.Endoscopy.Weighted.leviRationalClasses` proves
[`LeviRationalClassesStatement`](LeviRationalClasses.md). Let $L/k$ be a
Galois extension with group $\Gamma$, let $M$ be connected reductive over
$k$, and put $R=Z_M(\chi)$ and $P=P_M(\chi)$ for a $k$-cocharacter $\chi$.
Suppose $M(L)$ and $\Gamma$ act on $X$ with
$\sigma(gx)=\sigma(g)\sigma(x)$. For $x\in X^\Gamma$ with
$\operatorname{Stab}_{M(L)}(x)\subseteq R(L)$, inclusion induces a bijection

$$
R(L)^\Gamma\backslash (R(L)x)^\Gamma
\longrightarrow M(L)^\Gamma\backslash (M(L)x)^\Gamma.
$$

## Injectivity

Take representatives $p=rx$ and $q=sx$ with $r,s\in R(L)$. Equality of
their images gives $a\in M(L)^\Gamma$ with $aq=p$. Then $r^{-1}as$ fixes
$x$ and so belongs to $R(L)$. Multiplication on the left by $r$ and on
the right by $s^{-1}$ shows that $a\in R(L)$. The Galois action on the
Levi is the restriction of the ambient action, so the same $a$ witnesses
equality of the original classes.

## Surjectivity

Let $p=gx$ be a rational point of the ambient orbit. The
[transporter cocycle](../StableOrbit.md) has values
$c_\sigma=g^{-1}\sigma(g)$ in the stabilizer of $x$, hence in $R(L)$.
The proof constructs $a\in M(L)^\Gamma$ such that $ag\in R(L)$.

### Descending and lifting the flag

The [dynamic flag quotient theorem](../../GroupScheme/Dynamic/FlagQuotientProof.md)
gives a scheme $Q$ and a map $\pi:M\to Q$ whose fibres satisfy
$\pi(g)=\pi(h)$ exactly when $g^{-1}h\in P$ on every test scheme.
Since $R\subseteq P$, the point $w=\pi(g)$ is Galois fixed.

In `descendPoint`, factor $w$ through an affine open containing the image of
$\operatorname{Spec}L$. The open immersion is injective on points with
values in $L$, so the resulting point of the open remains fixed.
[`exists_desc_of_aut_invariant`](../../AlgebraicGeometry/LangWeil/SpaceFamily/FieldPoints.md)
descends this point by taking the values of its regular functions in
$L^\Gamma=k$. This works for infinite Galois extensions as well. The
composite of the descended morphism with the structure map is the identity
on $\operatorname{Spec}k$, since it is so after extension to $L$ and
`spec_hom_ext` detects this equality. Composing with the open immersion
now gives $y\in Q(k)$ extending to $w$.

In `liftCoset`, evaluate the local section of $\pi$ supplied by the flag
quotient theorem at $y$. Its value extends to $b\in M(L)^\Gamma$ with
$\pi(b)=\pi(g)$, so $u=b^{-1}g\in P(L)$.

### Projecting to the Levi

In `translateToLevi`, let $r$ be the limit at zero of
$\chi(t)u\chi(t)^{-1}$. This is the [Levi projection](../../GroupScheme/Dynamic/LimitMap.md),
so $r\in R(L)$. Since $b$ is fixed, $u^{-1}\sigma(u)=c_\sigma$.
Compatibility of limits with inversion, multiplication and restriction
along the coefficient automorphism gives $r^{-1}\sigma(r)$ as the limit
for $u^{-1}\sigma(u)$. But $c_\sigma$ centralizes $\chi$, so its own
conjugation orbit is constant. Separatedness of the affine group $M$
gives uniqueness of the limit and therefore

$$
r^{-1}\sigma(r)=c_\sigma=g^{-1}\sigma(g).
$$

It follows that $a=rg^{-1}$ is fixed by $\Gamma$ and $ag=r$. Thus $ap$
is rational, lies in $R(L)x$, and represents the same ambient rational
class as $p$. Its Levi class is the required preimage.

## Relation to Waldspurger

J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
`waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`,
§5.4, pp. 153–154, uses the bijection (4) to choose the representatives
in (3). There regularity gives the centralizer equality used in the
injectivity argument, and the proof of surjectivity compares the sizes
of two cohomology kernels. The direct construction above requires no
finiteness of the sets of classes. The rational base point and the
stabilizer inclusion are hypotheses of the group-action statement.
