# Realizing an integral isogeny of abelian torsion towers

`Langlands.AbelianScheme.pDivisibleIsogenyRealization` proves
`PDivisibleIsogenyRealizationStatement` over a perfect field of characteristic
$p$. Write $G=A[p^\infty]$ and $m=p^n$. The given tower maps $f:G\to H$
and $g:H\to G$ compose in both orders to multiplication by $m$. In the
formulas below, $a\gg b$ means first $a$, then $b$.

## The quotient and its reverse map

Let $N$ be the scheme kernel of $f_n:A[m]\to H_n$. Multiplication by $m$
on $A$ is an isogeny by `GroupScheme.multiplicationIsogeny`. Thus $A[m]$
is finite by base change, and $N$ is finite because it is closed in $A[m]$
(the target $H_n$ is finite and hence separated). The composite of the two
kernel inclusions embeds $N$ in $A$.

Multiplication by $m$ agrees on the source and target of the coset relation
for $N$, since it kills $N$. For any point $x$ of $A$, choose an affine open
about $[m]x$. Its inverse image by the finite morphism $[m]$ is affine and
contains every target of an arrow with source $x$. This verifies the affine
open hypothesis of `exists_abelian_quotient_of_finite_subgroup`.

The resulting quotient $q:A\to B$ is finite, flat and surjective. Its
scheme kernel has the same image as $N$ on every test scheme. Applying
this equality to the kernel inclusion itself proves that $[m]$ kills
$\ker q$. The map $s:B\to A$ given by `GroupScheme.IsogenyFactorization.lift`
therefore satisfies $q\gg s=[m]_A$. Precomposing with $q$ and using
`IsogenyFactorization.hom_ext` gives $s\gg q=[m]_B$.

## Identifying the towers

Write $J=B[p^\infty]$ and let $Q:G\to J$ and $S:J\to G$ be the images of
$q$ and $s$ under the additive functor `pDivisibleGroupFunctor`. They also
compose in both orders to $m$ times the identity. On every test scheme a
point of $A[m]$ is killed by $f_n$ exactly when its image in $A$ is killed
by $q$. This follows by cancelling the monomorphism $A[m]\to A$ in the
factorization through $N$. By `torsionMap_ι` and monicity of $B[m]\to B$,
this is equivalent to being killed by $Q_n$.

Multiplication by $m$ vanishes on level $n$. Since $g_n\gg f_n=0$ and
$S_n\gg Q_n=0$, the kernel comparison gives $g_n\gg Q_n=0$ and
$S_n\gg f_n=0$. Applying `PDivisibleGroup.levelDivision` twice gives integral
maps $u:H\to J$ and $v:J\to H$ with
\[
 m u=g\gg Q,\qquad m v=S\gg f.
\]
Cancellation by `PDivisibleGroup.Hom.pPower_nsmul_injective` first gives
$f\gg u=Q$ and $Q\gg v=f$. Consequently
\[
 m(u\gg v)=g\gg Q\gg v=g\gg f=m\,1_H,\qquad
 m(v\gg u)=S\gg f\gg u=S\gg Q=m\,1_J.
\]
Cancelling again produces the isomorphism $e:H\simeq J$ with forward map
$u$ and inverse $v$. The second required triangle follows from
$m(v\gg g)=S\gg f\gg g=mS$. The argument includes $n=0$, for which
$m=1$ and the identity on level zero vanishes.
